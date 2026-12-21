module
public import MCSSStatementBase

public import PhysicalSchedule
public import PaperFamily
public import ActiveClock

@[expose] public section

/-! The exact two integrals for the polynomial family, evaluated
in the original coordinates and on the original physical schedules. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F G : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}


namespace Physical

def activeTime (p : ι → ℝ) (w : List (ι × ℝ)) :=
  (w.map fun l => p l.1*l.2).sum

theorem clock_of_schedule (v : Trip F C a b) : activeTime wt v.schedule = v.clock := by
  induction v with
  | nil => rfl
  | cons hu p w ih =>
    rw [Trip.clock_cons,← ih,Trip.schedule]
    simp [activeTime]

theorem Coding.active_time (B : Coding V F C) (p : ι → ℝ) (hp : ∀ j, wt (B.code j) = p j)
    (v : Trip F C a b) (he : v.schedule = B.convertWord w) :
    v.clock = activeTime p w := by
  rw [← clock_of_schedule,he,convertWord,activeTime,List.map_map]
  simp [Function.comp_def,hp,activeTime]

end Physical

namespace Two.Family
variable {k : ℕ}

def errorSquare (q : State) := (q.2.1-q.1^2)^2

theorem physical_rate (k : ℕ) (q : State) (u : ℝ) :
    (act (fields k) u q).2.2 = wt u*(errorSquare q-highMoment k q) := by
  rw [Paper.Poly.rates]
  simp only [Paper.Poly.H,errorSquare,highMoment,pow_mul,sq_abs]

theorem physical_height (v : Trip (fields k) C a b) :
    b.2.2-a.2.2 = v.active errorSquare - v.amplitude k := by
  have he : Continuous errorSquare := by unfold errorSquare; fun_prop
  have hf (u : ℝ) : Continuous (fun q : State => wt u*(errorSquare q-highMoment k q)) :=
    continuous_const.mul (he.sub (cont_high k))
  have h₁ := along_w.above v hf (v.everywhere (fun q u _ => (physical_rate k q u).le))
  have h₂ := along_w.below v hf (v.everywhere (fun q u _ => (physical_rate k q u).ge))
  have h : b.2.2-a.2.2 = v.active (fun q => errorSquare q-highMoment k q) := le_antisymm h₁ h₂
  rw [h,v.active_sub he (cont_high k)]
  rfl

theorem physical_clock (v : Trip (fields k) C a b) :
    2*v.clock = v.time+b.1-a.1 := by
  induction v with
  | nil => change 2*0 = 0+_-_; ring
  | @cons a c b u hu s v ih =>
    obtain ⟨r,hr,h⟩ := mvt s.pos s.cont.fst (d := fun _ => u) (fun t ht => by
      simpa only [Paper.Poly.rates] using s.dx t ht)
    rw [s.finish,s.start] at h
    rw [Trip.clock_cons,Trip.time,wt]
    linarith only [h,ih]

theorem scaled_rate (k : ℕ) (hk : 4 ≤ k) (σ X Y : ℝ) :
    Paper.Poly.H k (σ*X) (σ^2*Y) = σ^4*((Y-X^2)^2-σ^(2*k-4)*X^(2*k)) := by
  have hh : σ^4*σ^(2*k-4) = σ^(2*k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [Paper.Poly.H,mul_pow,mul_pow,show σ^2*Y-σ^2*X^2 = σ^2*(Y-X^2) by ring,
    mul_pow,← pow_mul,show 2*2 = 4 by rfl,mul_sub,← mul_assoc,hh]

end Two.Family

namespace Physical
open Two.Family

theorem family_path {k : ℕ} (B : Coding V (fields k) C) (p : ι → ℝ)
    (hp : ∀ j, wt (B.code j) = p j) (h : Path V w a b) :
    2*activeTime p w = duration w+b.1-a.1 ∧
      ∃ v : Trip (fields k) C a b, v.schedule = B.convertWord w ∧
        b.2.2-a.2.2 = v.active errorSquare-v.amplitude k := by
  have hv (j : ι) : Continuous (V j) := by
    rw [B.action]
    have hc (j : Bool) : Continuous (fields k j) :=
      continuous_iff_continuousAt.mpr fun t => (analytic k j t).continuousAt
    unfold act
    exact ((hc false).const_smul (1-wt (B.code j))).add ((hc true).const_smul (wt (B.code j)))
  obtain ⟨v,he⟩ := (B.path_iff hv).mp h
  refine ⟨?_,v,he,physical_height v⟩
  have ht : v.time = duration w := by rw [← v.schedule_time,he,B.convertWord_time]
  rw [← B.active_time p hp v he,← ht,physical_clock]


def Balance {k : ℕ} (B : Coding V (fields k) C) (p : ι → ℝ) : Prop :=
  ∀ {w a b}, Path V w a b → 2*activeTime p w = duration w+b.1-a.1 ∧
    ∃ v : Trip (fields k) C a b, v.schedule = B.convertWord w ∧
      b.2.2-a.2.2 = v.active errorSquare-v.amplitude k

theorem family_balance (k : ℕ) :
    Balance (discrete (fields k)) (fun j => if j then 1 else 0) ∧
    Balance (interval (fields k)) (fun p => p.val) :=
  ⟨fun h => family_path (discrete (fields k)) _ (discrete_weight _) h,
    fun h => family_path (interval (fields k)) _ (interval_weight _) h⟩

end Physical

end Switching
