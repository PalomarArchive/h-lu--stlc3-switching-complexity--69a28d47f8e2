module
public import MCSSStatementBase

public import GraphPolynomial

@[expose] public section

/-! Transfer of the independent coefficient to the analytic invariant
graph. Adding the two residuals eliminates the x derivative exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def multiplier (x : ℝ) := 2*x+4*S x+8*polynomial (node x)

theorem sum_formula (U : Plane → ℝ) (x : ℝ) :
    residual true U (node x)+residual false U (node x) =
      2*U (node x)-(2*x+4*S x+8*U (node x))*de U (node x) := by
  simp only [residual,node_point,Z,G,fields]
  ring

theorem multiplier_factor :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧ ∀ x, multiplier x = x*C x := by
  apply quotient
  · have h : AnalyticAt ℝ (fun x => polynomial (node x)) 0 :=
      (polynomial_analytic _).comp node_analytic
    unfold multiplier S
    fun_prop
  have h : polynomial (node 0) = 0 := by rw [(poly_jet 0).1,P_initial]; norm_num [f]
  simp only [multiplier,h,S]
  norm_num

theorem algebra {u v a b c d w : ℝ} (hv : u = v+x^10*c)
    (hb : a = b+x^8*d) (hw : 2*x+4*S x+8*v = x*w) :
    2*u-(2*x+4*S x+8*u)*a =
    2*v-(2*x+4*S x+8*v)*b+x^9*((2-8*a)*x*c-w*d) := by
  rw [hv,hb]
  linear_combination -x^8*d*hw

theorem graph_transfer :
    Expansion 0 id 9 (residual true solution ∘ node) (fun x => x^8*lift0 x) := by
  obtain ⟨c,hc,he⟩ := node_value
  obtain ⟨d,hd,hf⟩ := node_partial
  obtain ⟨w,hw,hm⟩ := multiplier_factor
  have h : AnalyticAt ℝ (fun x => de solution (node x)) 0 :=
    AnalyticAt.comp (g := de solution) (f := node)
      (by rw [node_zero]; exact analytic_de solution_analytic) node_analytic
  refine ⟨fun x => (2-8*de solution (node x))*x*c x-w x*d x,by fun_prop,?_⟩
  filter_upwards [he,hf,node_tends.eventually invariant] with x hc' hd' h₀
  simp only [Function.comp_apply,id_eq] at hc' hd' ⊢
  rw [← poly_sum,← add_zero (residual true solution (node x)),← h₀,sum_formula,sum_formula]
  exact algebra hc' hd' (hm x)

theorem check :
    Expansion 0 id 9 (residual true solution ∘ node) (fun x => -369589791/1120*x^8) :=
  graph_transfer.chain lift_expansion

theorem graph_check :
    (fun x => residual true solution (node x) - (-369589791/1120*x^8))
      =O[𝓝 (0:ℝ)] (fun x => x^9) := check.bigO

end Switching.Two.Affine.Graph
