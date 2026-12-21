module
public import MCSSStatementBase

public import TraceWord

@[expose] public section

/-! A regularized square root. Taking the positive part handles
negative values of the signed transverse coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

def unitTest : ℝ → ℝ → ℝ := fun _ _ => 1

theorem unit_moment : MomentTest unitTest (fun _ x => x) :=
  ⟨continuous_const, fun _ _ _ => zero_le_one,fun _ => continuous_id,
    fun _ => rfl,fun _ x _ => hasDerivAt_id' x⟩

theorem truncated_sq (hδ : 0 < δ) (R : ℝ) (hx : 0 ≤ x) :
    x ≤ regular unitTest δ R (x^2)+δ ∧ regular unitTest δ R (x^2) ≤ x := by
  constructor
  · simpa [regular,cutoff,unitTest] using unit_moment.approximate hδ hx (H := 1) (fun _ _ => le_rfl)
  let P := fun t : ℝ => regular unitTest δ R (t^2)
  have h₁ : Continuous (regular unitTest δ R) :=
    continuous_iff_continuousAt.mpr (fun y => (unit_moment.diff hδ R y).continuousAt)
  have h₂ : Continuous P := h₁.comp (continuous_id.pow 2)
  have h₃ (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt P (t/max δ t) t := by
    convert (unit_moment.diff hδ R (t^2)).comp t ((hasDerivAt_id' t).fun_pow 2) using 1
    · rfl
    simp [cutoff,unitTest,Real.sqrt_sq ht.1.le]
    ring
  have h₄ := mvtUpper hx h₂.continuousOn h₃ (L := 1)
    (fun t ht => (div_le_one (by positivity)).mpr (le_max_right _ _))
  simpa [P,regular] using h₄

theorem truncated (hδ : 0 < δ) (R y : ℝ) :
    |Real.sqrt y-max 0 (regular unitTest δ R y)| ≤ δ := by
  rcases le_total 0 y with hy|hy
  · obtain ⟨h₁,h₂⟩ := truncated_sq hδ R (Real.sqrt_nonneg y)
    rw [Real.sq_sqrt hy] at h₁ h₂
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le (Real.sqrt_nonneg _) h₂))]
    linarith only [h₁,le_max_right (0:ℝ) (regular unitTest δ R y)]
  have h₁ : Continuous (regular unitTest δ R) :=
    continuous_iff_continuousAt.mpr (fun y => (unit_moment.diff hδ R y).continuousAt)
  have h₂ := mvtLower hy h₁.continuousOn (d := cutoff unitTest δ R) (L := 0)
    (fun t _ => unit_moment.diff hδ R t) (fun _ _ => by unfold cutoff unitTest; positivity)
  have h₃ : regular unitTest δ R 0 = 0 := by simp [regular]
  have h₄ : regular unitTest δ R y ≤ 0 := by linarith
  rw [max_eq_left h₄,Real.sqrt_eq_zero_of_nonpos hy,sub_zero,abs_zero]
  exact hδ.le

theorem truncated_gap (hδ : 0 < δ) (R x y : ℝ) :
    |Real.sqrt x-Real.sqrt y| ≤ |regular unitTest δ R x-regular unitTest δ R y|+2*δ := by
  let f := regular unitTest δ R
  have h₀ : |max 0 (f x)-max 0 (f y)| ≤ |f x-f y| := by
    rcases le_total 0 (f x) with hx|hx <;> rcases le_total 0 (f y) with hy|hy
    · rw [max_eq_right hx,max_eq_right hy]
    · rw [max_eq_right hx,max_eq_left hy,sub_zero,abs_of_nonneg hx]
      linarith only [hy,le_abs_self (f x-f y)]
    · rw [max_eq_left hx,max_eq_right hy,zero_sub,abs_neg,abs_of_nonneg hy]
      linarith only [hx,neg_le_abs (f x-f y)]
    · rw [max_eq_left hx,max_eq_left hy,sub_zero,abs_zero]; exact abs_nonneg _
  have h₁ := truncated hδ R x
  have h₂ := truncated hδ R y
  rw [abs_sub_comm] at h₂
  have h₃ := abs_sub_le (Real.sqrt x) (max 0 (f x)) (Real.sqrt y)
  have h₄ := abs_sub_le (max 0 (f x)) (max 0 (f y)) (Real.sqrt y)
  unfold f at h₀ h₃ h₄
  linarith only [h₀,h₁,h₂,h₃,h₄]

end Switching.Two
