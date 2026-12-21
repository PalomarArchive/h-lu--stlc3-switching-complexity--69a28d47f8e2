module

public import AuxSeed.CoarseWord

@[expose] public section

/-! Coarse crossing cost. The positive coefficient after multiplication
by β is explicit and uniform in the number of subdivisions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

namespace Trip
def Peak (w : Trip F C a b) (r : ℝ) : Prop :=
  w.On (fun q => |q.1| ≤ r) ∧ ∀ t, w.On (fun q => |q.1| ≤ t) → r ≤ t

theorem hasPeak (w : Trip F C a b) (J : Shape F k) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) : ∃ r, w.Peak r := by
  obtain ⟨q,hq,he⟩ := w.peak (fun q => |q.1|)
  exact ⟨|q.1|,J.peak_bound w hc hs hq,fun _ h => he _ h.nodes⟩
end Trip

theorem cost_cancel {q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (h : ∀ d : ℝ, 0 ≤ d → d^p*r^3 ≤ 3*10^33*E+3*r^2*d^(p+1)*q) :
    r^(p+3) ≤ (6*10^33*6^p)*(q:ℝ)^p*E := by
  let d := r/(6*q)
  have hd : 0 < d := by unfold d; positivity
  have he : d*(6*q) = r := div_mul_cancel₀ _ (by positivity)
  have hw : 2*(3*r^2*d^(p+1)*q) = d^p*r^3 := by
    rw [pow_succ d]
    linarith only [congrArg (fun t => d^p*r^2*t) he]
  have hh : d^p*r^3 ≤ 6*10^33*E := by linarith only [hw,h d hd.le]
  calc
    _ = (6*q:ℝ)^p*(d^p*r^3) := by
      rw [← mul_assoc,← mul_pow,mul_comm _ d,he,pow_add]
    _ ≤ (6*q:ℝ)^p*(6*10^33*E) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_pow]; ring

namespace Flat
variable (hf : Flat J)
include hf

theorem cost (i : Kind) (w : Trip F i.allows 0 b)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hx : b.1 = 0)
    (ht : J.M*w.time ≤ 1) (ht' : w.time ≤ 1) (hp : w.Peak r) (hr : 0 < r) :
    0 < w.liveCount ∧ r^(i.j+2) ≤ (6*10^33*6^i.power)*(w.liveCount:ℝ)^i.power*w.energy := by
  have ht₀ : 0 < w.time := hr.trans_le (hp.2 _ (J.radius w i.pc hs) |>.trans (by simp))
  have hq : 0 < w.liveCount := by
    by_contra! h
    have hh := w.active_const J i.pc hs 1
    rw [Trip.live_zero (Nat.eq_zero_of_le_zero h),hx] at hh
    change 0 = (w.time+0-0)/2*1 at hh
    linarith
  refine ⟨hq,cost_cancel hr hq ?_⟩
  intro d hd
  obtain ⟨q,hq,he⟩ := w.peak (fun q => |q.1|)
  have heq : r = |q.1| := le_antisymm (hp.2 _ (J.peak_bound w i.pc hs hq)) (he _ hp.1.nodes)
  obtain ⟨hl,hu⟩ := he _ (hf.telescope i w hs hp.1 ht ht' hd).2
  rw [hx] at hl
  change d^i.power*q.1^3 ≤ d^i.power*(0:ℝ)^3+_ at hu
  have ha : d^i.power*r^3 = |d^i.power*q.1^3| := by
    rw [heq,abs_mul,abs_pow,abs_pow,abs_of_nonneg hd]
  rw [ha,abs_le]
  constructor <;> linarith only [hl,hu]

theorem coarse (i : Kind) (hβ : 0 < β) :
    ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip F i.allows 0 b),
      b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
      0 < w.liveCount ∧ c₀*r^(i.j+2)/(w.liveCount:ℝ)^i.power ≤ β*w.energy := by
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := J.safe
  let K : ℝ := 6*10^33*6^i.power
  have hK : 0 < K := by unfold K; positivity
  refine ⟨β/K,δ,by positivity,hδ,?_⟩
  intro b w hx ht r hp hr
  have hs := h₃ i.pc w (by simpa using hδ.le) ht
  obtain ⟨hq,hc⟩ := hf.cost i w hs hx
    (by linarith only [h₂,mul_le_mul_of_nonneg_left ht J.Mpos.le]) (ht.trans h₁) hp hr
  change r^(i.j+2) ≤ K*_ *w.energy at hc
  refine ⟨hq,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hK]
  linarith only [mul_le_mul_of_nonneg_left hc hβ.le]

end Flat

end ProofSeedSwitching.Two
