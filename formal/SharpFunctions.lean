module
public import MCSSStatementBase

public import SharpOccupation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! The three tests used in the moment comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


namespace Kind
variable (i : Kind)
def rem (k : ℕ) : ℝ := ((2*k:ℕ):ℝ)-i.α
theorem rem_pos (hk : 4 ≤ k) : 0 < i.rem k := by
  unfold rem
  have h : (8:ℝ) ≤ ((2*k:ℕ):ℝ) := by exact_mod_cast (by omega : 8 ≤ 2*k)
  linarith [i.αle]
theorem rem_mul (hk : 4 ≤ k) (hx : 0 ≤ x) : x^(i.rem k)*x^i.α = x^(2*k) := by
  rw [← Real.rpow_add_of_nonneg hx (i.rem_pos hk).le i.αpos.le,rem,sub_add_cancel,Real.rpow_natCast]

def anti (x : ℝ) := x^(i.α+1)/(1+i.α)
def antiHigh (k : ℕ) (x : ℝ) := x^(2*k+1)/(2*(k:ℝ)+1)
theorem anti_mem (hx : 0 ≤ x) : i.anti x = x*(x^i.α/(1+i.α)) := by
  unfold anti
  rw [Real.rpow_add_of_nonneg hx i.αpos.le zero_le_one,Real.rpow_one]; ring
theorem antiHigh_eq (k : ℕ) (x : ℝ) :
    antiHigh k x = x*(x^(2*k)/(2*(k:ℝ)+1)) := by unfold antiHigh; rw [pow_succ]; ring
theorem cont_anti : Continuous i.anti := by
  have := i.αpos
  exact (Real.continuous_rpow_const (by positivity : 0 ≤ i.α+1)).div_const _
theorem anti_zero : i.anti 0 = 0 := by rw [i.anti_mem le_rfl,zero_mul]
theorem danti (hx : 0 < x) : HasDerivAt i.anti (x^i.α) x := by
  have := i.αpos
  convert (Real.hasDerivAt_rpow_const (x := x) (p := i.α+1)
    (Or.inl hx.ne')).div_const (1+i.α) using 1
  · rfl
  rw [add_sub_cancel_right]
  field_simp
  ring
theorem dantiHigh (k : ℕ) (x : ℝ) : HasDerivAt (antiHigh k) (x^(2*k)) x := by
  convert ((hasDerivAt_id' x).fun_pow (2*k+1)).div_const (2*(k:ℝ)+1) using 1
  · rfl
  simp
  field_simp

theorem first_test : MomentTest (fun _ x => x^i.α) (fun _ => i.anti) :=
  ⟨(Real.continuous_rpow_const i.αpos.le).comp continuous_snd,
   fun _ _ hx => Real.rpow_nonneg hx.1 _,fun _ => i.cont_anti,fun _ => i.anti_zero,
   fun _ _ hx => i.danti hx⟩

theorem second_test : MomentTest (fun R x => R^i.α-x^i.α)
    (fun R x => R^i.α*x-i.anti x) := by
  have hc := Real.continuous_rpow_const i.αpos.le
  refine ⟨(hc.comp continuous_fst).sub (hc.comp continuous_snd),
    fun _ _ h => sub_nonneg.mpr (Real.rpow_le_rpow h.1 h.2 i.αpos.le),
    fun _ => (continuous_const.mul continuous_id).sub i.cont_anti,
    fun _ => by simp [anti_zero],?_⟩
  intro R x hx
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (R^i.α)).fun_sub (i.danti hx)

theorem third_test (hk : 4 ≤ k) : MomentTest (fun R x => R^(i.rem k)*x^i.α-x^(2*k))
    (fun R x => R^(i.rem k)*i.anti x-antiHigh k x) := by
  have hc := Real.continuous_rpow_const (i.rem_pos hk).le
  have ha := Real.continuous_rpow_const i.αpos.le
  refine ⟨((hc.comp continuous_fst).mul (ha.comp continuous_snd)).sub
    (continuous_snd.pow (2*k)),?_,?_,?_,?_⟩
  · intro R x h
    rw [sub_nonneg,← i.rem_mul hk h.1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.1 h.2 (i.rem_pos hk).le)
      (Real.rpow_nonneg h.1 _)
  · intro R; exact (continuous_const.mul i.cont_anti).sub (by unfold antiHigh; fun_prop)
  · intro R; simp [i.anti_zero,antiHigh]
  · intro R x hx
    exact ((i.danti hx).const_mul (R^(i.rem k))).sub (dantiHigh k x)
end Kind

namespace Trip
def normA (w : Trip F C a b) (i : Kind) (L : ℝ) := w.mass i L/L
def normB (w : Trip F C a b) (k : ℕ) (L : ℝ) := w.amplitude k/L^(2*k+1)
def normE (w : Trip F C a b) (k : ℕ) (L : ℝ) := w.energy/L^(2*k+1)

theorem high_scale (w : Trip F C a b) (k : ℕ) (hL : 0 < L) :
    w.active (fun q => (|q.1|/L)^(2*k)) = L*w.normB k L := by
  have hh : (fun q : State => (|q.1|/L)^(2*k)) =
      (fun q => (L^(2*k))⁻¹*highMoment k q) := by
    funext q; rw [highMoment,div_pow,div_eq_inv_mul]
  rw [hh,w.active_mul,normB,amplitude,pow_succ]
  field_simp

theorem low_scale (w : Trip F C a b) (i : Kind) (hL : 0 < L) :
    w.active (fun q => (|q.1|/L)^i.α) = L*w.normA i L := by
  rw [normA,mul_div_cancel₀ _ hL.ne']
  rfl
end Trip

namespace Descent
variable {w : Trip F C 0 (0,0,z)}

theorem normA (hw : Descent J L w) (i : Kind) :
    w.normA i L ∈ Icc 0 (J.cap^i.α) := by
  rw [Trip.normA]
  exact ⟨div_nonneg (w.mass_nonneg hw.pc i hw.pos) hw.pos.le,
    (div_le_iff₀ hw.pos).mpr (by rw [mul_comm]; exact hw.mass_le i)⟩
theorem normB (hw : Descent J L w) :
    w.normB k L ∈ Icc 0 (J.cap^(2*k)) := by
  have := hw.pos
  exact ⟨div_nonneg (w.amp_nonneg hw.pc k) (by positivity),
    (div_le_iff₀ (by positivity)).mpr hw.amplitude_le⟩
theorem normE (hw : Descent J L w) :
    w.normE k L ∈ Icc 0 J.cap := by
  have := hw.pos
  exact ⟨div_nonneg (w.en_nonneg hw.pc) (by positivity),
    (div_le_iff₀ (by positivity)).mpr hw.energy⟩
end Descent

end Switching.Two
