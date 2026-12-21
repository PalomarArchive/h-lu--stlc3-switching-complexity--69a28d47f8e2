module
public import MCSSStatementBase

public import MatrixPartial

@[expose] public section

/-! Differentiate the joint identity in the optimizing parameter.
Division by r⁴ is performed away from zero and extended continuously. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

theorem theta_partial (r l : ℝ) : HasDerivAt (fun t => theta r 19 t) (r^4) l := by
  simpa only [theta,one_mul] using (((hasDerivAt_id' l).mul_const (r^4)).const_add
    (3/2*r^2+19*r^3))

theorem optimal_stationary : HasDerivAt optimal 0 best := by
  have h := (((((hasDerivAt_id' best).add_const (2549/16)).pow 2).const_mul
    (3/2)).sub_const gain)
  unfold optimal
  convert h using 1
  norm_num [best]

theorem parameter_identity (hA : AnalyticAt ℝ A (r,best))
    (hH : AnalyticAt ℝ height (along r))
    (he : ∀ᶠ t in 𝓝 (r,best), H₀ t.1 (theta t.1 19 t.2) =
      optimal t.2*t.1^8+t.1^9*A t) :
    de height (along r)*r^4 = r^9 * de A (r,best) := by
  have hx : Tendsto (fun l : ℝ => (r,l)) (𝓝 best) (𝓝 (r,best)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he' : (fun l => height (r,theta r 19 l)) =ᶠ[𝓝 best]
      (fun l => optimal l*r^8+r^9*A (r,l)) := hx.eventually he
  have hL := (de_deriv (r := r) (η := curve r) hH).comp_of_eq best (theta_partial r best) rfl
  have hR := (optimal_stationary.mul_const (r^8)).add
    ((de_deriv hA).const_mul (r^9))
  have hh := hL.unique (hR.congr_of_eventuallyEq he')
  simpa only [zero_mul,zero_add,along] using hh

theorem partial_eta :
    Expansion 0 id 5 (fun t => de height (along t)) (fun _ => 0) := by
  have hu : AnalyticAt ℝ (@Prod.fst ℝ ℝ) (0,best) := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hv : AnalyticAt ℝ (@Prod.snd ℝ ℝ) (0,best) := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  obtain ⟨A,hA,he⟩ := optimal_curve hu rfl hv
  have hv' : AnalyticAt ℝ (fun t : ℝ => (t,best)) 0 := (analyticAt_id (𝕜 := ℝ)).prod analyticAt_const
  have h₁ : AnalyticAt ℝ (fun t => de A (t,best)) 0 := (analytic_de hA).comp (f := fun t : ℝ => (t,best)) hv'
  refine ⟨fun t => de A (t,best),h₁,?_⟩
  have h₂ := analytic_de analytic_height
  rw [← along_zero] at h₂
  have h₃ : ContinuousAt (fun t : ℝ => 0 + id t^5*de A (t,best)) 0 := by
    exact continuousAt_const.add ((continuousAt_id.pow 5).mul h₁.continuousAt)
  refine cancel_punctured (u := fun t => de height (along t)) (h₂.comp (analytic_along 0)).continuousAt h₃ ?_
  have ht : Tendsto along (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (analytic_along 0).continuousAt.tendsto
  have hx := hv'.continuousAt.tendsto
  have hh := ht.eventually analytic_height.eventually_analyticAt
  have hy := hx.eventually hA.eventually_analyticAt
  have hw := hx.eventually he.eventually_nhds
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds,
    hy.filter_mono nhdsWithin_le_nhds,hw.filter_mono nhdsWithin_le_nhds] with r hr hh' hy' hw'
  have hr' : r ≠ 0 := hr
  apply mul_right_cancel₀ (pow_ne_zero 4 hr')
  rw [parameter_identity hy' hh' hw']
  simp only [id_eq,zero_add]
  ring

end Switching.Two.Affine.Flow
