module
public import MCSSStatementBase

public import LowScaledRate

@[expose] public section

/-! For any positive insertion time tending to zero, the normalized height has the same leading coefficient as the residual on the outgoing graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


theorem inserted_height (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hσ : Tendsto σ (𝓝[>] 0) (𝓝[>] 0))
    (hb : Tendsto (fun u => residual f a u/u^k) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun r => defect a (insertFlow f a (σ r) r)/(σ r*r^k))
      (𝓝[>] 0) (𝓝 B) := by
  obtain ⟨K,hK,h₁⟩ := defect_control hf ha
  obtain ⟨hs,hp⟩ := tendsto_nhdsWithin_iff.mp hσ
  have hd := defect_deriv hf ha
  have hh := (insert_lim hf ha).eventually h₁
  have h₀ : ∀ᶠ r in 𝓝 (0:ℝ), defect a (insertFlow f a 0 r) = 0 := by
    filter_upwards [ha.lim.eventually (flow_start hf)] with r he
    simp only [insertFlow,he,defect,sub_self]
  have ht := hs.const_mul K
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := Metric.tendsto_nhds.mp (moved_power hf hz ha hb) _ (half_pos hε)
  have h₂ := quarter_small (P := fun s r =>
      HasDerivAt (fun t => defect a (insertFlow f a t r)) (defectRate f a (insertFlow f a s r)) s ∧
      |defectRate f a (insertFlow f a s r)-residual f a (insertFlow f a s r).1| ≤
        K * |defect a (insertFlow f a s r)| ∧
      dist (residual f a (insertFlow f a s r).1/r^k) B < ε/2)
    (((hd.and hh).filter_mono quarter_lim).and hc |>.mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩) hs
  have h₃ := ((hs.const_mul (2*(ε/2+|B|))).const_mul K)
  rw [mul_zero,mul_zero] at h₃
  filter_upwards [pos_right,hp,small h₀,h₂,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h₃.eventually (gt_mem_nhds (half_pos hε))] with r hr ht' h₀' hw hkt hε'
  let p := fun t => insertFlow f a t r
  let w := fun t => defect a (p t)/r^k
  let d := fun t => defectRate f a (p t)/r^k
  have hm (t) (ht : t ∈ Icc 0 (σ r)) : |d t-B| ≤ ε/2+K*|w t| := by
    obtain ⟨_,hs',hb'⟩ := hw t ht
    rw [Real.dist_eq] at hb'
    apply (abs_sub_le _ (residual f a (p t).1/r^k) _).trans
    rw [add_comm (ε/2)]
    apply add_le_add _ hb'.le
    unfold d w
    rw [← sub_div,abs_div,abs_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs' (abs_nonneg _)
  have he := reach_average (w := w) (d := d) (show 0 < σ r from ht') hK.le (le_of_lt hkt)
    (half_pos hε).le (fun _ ht => (hw _ ht).1.div_const _) (by simp [w,p,h₀']) hm
  rw [Real.dist_eq,mul_comm (σ r),← div_div]
  exact he.trans_lt (by linarith only [hε'])

end Switching.Low

