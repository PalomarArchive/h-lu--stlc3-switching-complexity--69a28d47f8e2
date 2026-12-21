module
public import MCSSStatementBase

public import LowStationary

@[expose] public section

/-! Average rate on a shrinking interval when the scalar speed differs from the forcing by at most K times the height. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


lemma reach_average {w d : ℝ → ℝ} {D : ℝ} (ht : 0 < t) (hk : 0 ≤ K)
    (hl : K*t ≤ 1/2) (hp : 0 ≤ D)
    (hw : ∀ s ∈ Icc 0 t, HasDerivAt w (d s) s) (h₀ : w 0 = 0)
    (hd : ∀ s ∈ Icc 0 t, |d s-A| ≤ D+K*|w s|) :
    |w t/t-A| ≤ D+K*(2*(D+|A|)*t) := by
  have hc : ContinuousOn w (Icc 0 t) := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hc.abs
  have h (u) (hu : u ∈ Icc 0 t) (hu' : 0 < u) : ∃ s ∈ Icc 0 t, w u = d s*u := by
    obtain ⟨s,hs,he⟩ := mvt hu' (hc.mono (Icc_subset_Icc_right hu.2))
      (fun s hs => hw s ⟨hs.1.le,hs.2.le.trans hu.2⟩)
    exact ⟨s,⟨hs.1.le,hs.2.le.trans hu.2⟩,by simpa [h₀] using he⟩
  have hb : |w u| ≤ 2*(D+|A|)*t := by
    rcases hu.1.eq_or_lt with he|he
    · rw [← he,h₀,abs_zero]; positivity
    obtain ⟨s,hs,hs'⟩ := h u hu he
    have h₁ : |d s| ≤ D+K*|w u|+|A| := by
      have he₁ := abs_sub_le (d s) A 0
      rw [sub_zero,sub_zero] at he₁
      exact he₁.trans (add_le_add_left ((hd _ hs).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hm hs) hk) _)) _)
    have h₂ : |w u| ≤ (D+K*|w u|+|A|)*t := by
      conv_lhs => rw [hs',abs_mul,abs_of_pos he]
      exact mul_le_mul h₁ hu.2 he.le (abs_nonneg _ |>.trans h₁)
    linarith only [h₂,mul_le_mul_of_nonneg_right hl (abs_nonneg (w u))]
  obtain ⟨s,hs,hs'⟩ := h t (right_mem_Icc.mpr ht.le) ht
  rw [hs',mul_div_cancel_right₀ _ ht.ne']
  exact (hd _ hs).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    ((hm hs).trans hb) hk) _)

lemma small_rectangle {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ p : Plane in 𝓝 0, 0 < p.2 → P p.1 p.2)
    (hs : Tendsto σ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 (σ r), P s r := by
  obtain ⟨δ,hd,he⟩ := box h
  filter_upwards [pos_right,small (gt_mem_nhds hd),hs.eventually (gt_mem_nhds hd)]
    with r hr hr' hh s ht
  apply he s r _ _ hr
  · rw [abs_of_nonneg ht.1]; exact ht.2.trans hh.le
  rw [Real.norm_of_nonneg hr.le]; exact hr'.le

end Switching.Low

