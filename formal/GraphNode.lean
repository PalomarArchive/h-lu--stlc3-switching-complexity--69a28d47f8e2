module
public import MCSSStatementBase

public import GraphScaled

@[expose] public section

/-! The value and Y derivative along the curve in the graph check. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


theorem node_tends : Tendsto node (𝓝 0) (𝓝 0) := by
  simpa only [node_zero] using node_analytic.continuousAt.tendsto

theorem node_value :
    Expansion 0 id 10 (solution ∘ node) (polynomial ∘ node) := by
  obtain ⟨B,hB,he⟩ := scaled
  have ha : AnalyticAt ℝ (fun x : ℝ => (x,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨fun x => B (x,0), hB.comp (f := fun x : ℝ => (x,(0:ℝ))) ha,?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually he] with x hx
  rw [scale_slice,difference] at hx
  exact sub_eq_iff_eq_add'.mp hx

theorem scaled_identity {B : Plane → ℝ}
    (hs : AnalyticAt ℝ solution (node x)) (hb : AnalyticAt ℝ B (x,0))
    (he : ∀ᶠ p in 𝓝 (x,(0:ℝ)), difference (scale p) = p.1^10*B p) :
    (de solution (node x)-de polynomial (node x))*x^2 = x^10 * de B (x,0) := by
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hn : (fun t => difference (x,center x+x^2*t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => x^10*B (x,t) := ht.eventually he
  have hy : HasDerivAt (fun t => center x+x^2*t) (x^2) (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (x^2)).const_add (center x))
  have h₁ := (de_deriv (r := x) (η := center x) hs).comp_of_eq 0 hy (by simp)
  have h₂ := (de_deriv (r := x) (η := center x) (polynomial_analytic _)).comp_of_eq 0 hy (by simp)
  have h := (h₁.sub h₂).unique (((de_deriv hb).const_mul (x^10)).congr_of_eventuallyEq hn)
  rw [sub_mul]
  exact h

theorem node_partial :
    Expansion 0 id 8 (de solution ∘ node) (de polynomial ∘ node) := by
  obtain ⟨B,hB,he⟩ := scaled
  have ha : AnalyticAt ℝ (fun x : ℝ => (x,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have h₁ := (analytic_de hB).comp (f := fun x : ℝ => (x,(0:ℝ))) ha
  refine ⟨fun t => de B (t,0),h₁,?_⟩
  have hu : AnalyticAt ℝ (de solution ∘ node) 0 :=
    AnalyticAt.comp (g := de solution) (by rw [node_zero]; exact analytic_de solution_analytic)
      node_analytic
  have hv := (analytic_de (polynomial_analytic _)).comp node_analytic
  refine cancel_punctured hu.continuousAt
    (hv.add ((analyticAt_id.pow 8).mul h₁)).continuousAt ?_
  have hh := node_tends.eventually solution_analytic.eventually_analyticAt
  have ht := ha.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds,
    (ht.eventually hB.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (ht.eventually he.eventually_nhds).filter_mono nhdsWithin_le_nhds] with x hx hs hb he'
  have hx' : x ≠ 0 := hx
  change de solution (node x) = de polynomial (node x)+x^8*de B (x,0)
  apply sub_eq_iff_eq_add'.mp
  apply mul_right_cancel₀ (pow_ne_zero 2 hx')
  rw [scaled_identity hs hb he']
  ring

end Switching.Two.Affine.Graph
