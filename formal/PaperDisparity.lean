module
public import MCSSStatementBase

public import PaperWindow

@[expose] public section

/-! A bound of order h² for the discrepancy in the auxiliary y. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}


def disparity (X ψ Y : ℝ → ℝ) (τ t : ℝ) := Y t-ψ (X (τ+t))
def responseRate (X ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (τ α t : ℝ) :=
  g (riseX X τ α t) (Y t)-g (X (τ+t)) (ψ (X (τ+t)))

structure Response (X ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (r τ h α : ℝ) : Prop where
  input : α ∈ Icc 0 (retreat X τ h)
  start : Y 0 = ψ (X τ)
  bounded : ∀ t ∈ Icc 0 h, |Y t| ≤ r
  cont : ContinuousOn Y (Icc 0 h)
  ode : ∀ t ∈ Ioo 0 h, HasDerivAt Y (g (riseX X τ α t) (Y t)) t

namespace Response
variable (p : Response X ψ g Y r τ h α) (T : Window X ψ g ν C L τ h)
include p

theorem initial : disparity X ψ Y τ 0 = 0 := by simp [disparity,p.start]

include T
theorem continuous : ContinuousOn (disparity X ψ Y τ) (Icc 0 h) :=
  p.cont.sub (fun _ ht => (T.dy _ ht).continuousAt.continuousWithinAt)

theorem diff (ht : t ∈ Ioo 0 h) :
    HasDerivAt (disparity X ψ Y τ) (responseRate X ψ g Y τ α t) t :=
  (p.ode t ht).fun_sub (T.dy t (Ioo_subset_Icc_self ht))

theorem difference (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
    (ht : t ∈ Icc 0 h) : |disparity X ψ Y τ t| ≤ 2*B*h^2 := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  have hl : L ≤ r := by linarith only [hr,hL]
  have hB := zero_le_one.trans B₀.constant
  let f := disparity X ψ Y τ
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh.le) (p.continuous T).abs
  have hd (u : ℝ) (hu : u ∈ Ioo 0 s) :
      |responseRate X ψ g Y τ α u| ≤ B*(h+|f s|) := by
    have hu' := Icc_subset_Icc_right hs.2 (Ioo_subset_Icc_self hu)
    have h₁ := B₀.lip _ _ _ _ ((T.line p.input hu').trans hr) (p.bounded _ hu')
      ((T.ref_bound hu').trans hl) ((T.ordinate _ hu').trans hl)
    exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (T.close p.input hu') (hm hu')) hB)
  have h₂ := mvtAbs hs.1 ((p.continuous T).mono (Icc_subset_Icc_right hs.2))
    (fun u hu => p.diff T (Ioo_subset_Ioo_right hs.2 hu)) hd
  rw [p.initial,sub_zero,sub_zero] at h₂
  have h₃ : |f s| ≤ B*(h+|f s|)*h := h₂.trans
    (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  exact (show |f t| ≤ |f s| from hm ht).trans (by
    linarith only [h₃,mul_le_mul_of_nonneg_right hb (abs_nonneg (f s))])

def remainder (κ B C : ℝ) := 2*B+2*B^2+|κ| *C

theorem rate (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
    (ht : t ∈ Icc 0 h) :
    |responseRate X ψ g Y τ α t-κ*((1-ν)*t-α)| ≤ remainder κ B C *L*h := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  have hl : L ≤ 2*L := by linarith only [hL]
  have hB := zero_le_one.trans B₀.constant
  have h₁ := B₀.expansion hr (T.line p.input ht) ((T.ref_bound ht).trans hl)
    ((T.ordinate t ht).trans hl) (p.bounded t ht)
  have h₂ : |responseRate X ψ g Y τ α t-κ*offset X τ α t| ≤
      B*(2*L)*h+B*(2*B*h^2) := h₁.trans (add_le_add
        (mul_le_mul_of_nonneg_left (T.close p.input ht) (by positivity))
        (mul_le_mul_of_nonneg_left (p.difference T B₀ hr hb ht) hB))
  apply (abs_sub_le _ (κ*offset X τ α t) _).trans
  rw [← mul_sub κ,abs_mul]
  unfold remainder
  linarith only [h₂,mul_le_mul_of_nonneg_left (T.expand α ht) (abs_nonneg κ),
    mul_le_mul_of_nonneg_left T.run.short (show 0 ≤ B^2*h by positivity)]
end Response

end Switching.Two.Paper
