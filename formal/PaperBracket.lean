module
public import MCSSStatementBase

public import PaperDisparity

@[expose] public section

/-! The endpoint residual changes sign strictly. Its first order term
also centres the linear profile for any choice of an interior root. -/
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


def primitive (κ ν α t : ℝ) := κ*((1-ν)*t/2-α)*t

theorem primitive_diff (κ ν α t : ℝ) :
    HasDerivAt (primitive κ ν α) (κ*((1-ν)*t-α)) t := by
  have ht := hasDerivAt_id' t
  have h₀ := (((((ht.const_mul (1-ν)).div_const 2).sub_const α).const_mul κ).mul ht)
  convert h₀ using 1
  · rfl
  ring

namespace Response
variable (p : Response X ψ g Y r τ h α) (T : Window X ψ g ν C L τ h)
  (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
include p T B₀ hr hb

theorem residual :
    |disparity X ψ Y τ h-primitive κ ν α h| ≤ remainder κ B C *L*h^2 := by
  have h₁ : Continuous (primitive κ ν α) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_diff _ _ _ t).continuousAt
  have h₂ := mvtAbs T.run.length.le ((p.continuous T).sub h₁.continuousOn)
    (fun t ht => (p.diff T ht).fun_sub (primitive_diff κ ν α t))
    (fun t ht => p.rate T B₀ hr hb (Ioo_subset_Icc_self ht))
  simpa only [Pi.sub_apply,p.initial,show primitive κ ν α 0 = 0 by simp [primitive],
    sub_zero,sq,mul_assoc] using h₂

variable (hk : 0 < κ) (hc : C*L ≤ (1-ν)/4) (hd : remainder κ B C *L ≤ κ*(1-ν)/8)
include hk hd

theorem positive (hα : α = 0) : 0 < disparity X ψ Y τ h := by
  have hh := T.run.length
  have h₁ := (abs_le.mp (p.residual T B₀ hr hb)).1
  rw [hα,primitive] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hd (sq_nonneg h),
    mul_pos (mul_pos hk (sub_pos.mpr T.run.active.2)) (sq_pos_of_pos hh)]

include hc in
theorem negative (hα : α = retreat X τ h) : disparity X ψ Y τ h < 0 := by
  have hh := T.run.length
  have h₁ := (abs_le.mp (p.residual T B₀ hr hb)).2
  have h₂ : 3*(1-ν)*h/4 ≤ α := by
    rw [hα,retreat]
    linarith only [(abs_le.mp (T.linear h (right_mem_Icc.mpr hh.le))).2,
      mul_le_mul_of_nonneg_right hc hh.le]
  unfold primitive at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hd (sq_nonneg h),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hk hh).le,
    mul_pos (mul_pos hk (sub_pos.mpr T.run.active.2)) (sq_pos_of_pos hh)]

omit hd in
theorem centered (hy : disparity X ψ Y τ h = 0) :
    |α-(1-ν)*h/2| ≤ remainder κ B C/κ*L*h := by
  have hh := T.run.length
  have h₁ := p.residual T B₀ hr hb
  rw [hy,zero_sub,abs_neg,primitive,abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hh,
    abs_sub_comm] at h₁
  apply le_of_mul_le_mul_left _ hk
  apply le_of_mul_le_mul_right _ hh
  exact h₁.trans_eq (by field_simp)
end Response

theorem zero_inside {f : ℝ → ℝ} (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h))
    (hl : 0 < f 0) (hr : f h < 0) : ∃ α ∈ Ioo 0 h, f α = 0 := by
  obtain ⟨α,hα,he⟩ := intermediate_value_Icc' hh.le hc (show (0:ℝ) ∈ Icc (f h) (f 0)
    from ⟨hr.le,hl.le⟩)
  exact ⟨α,⟨hα.1.lt_of_ne (by rintro rfl; exact hl.ne he.symm),
    hα.2.lt_of_ne (by rintro rfl; exact hr.ne he)⟩,he⟩

end Switching.Two.Paper
