module
public import MCSSStatementBase

public import GraphNode

@[expose] public section

/-! Independent evaluation of the two signed residuals, by polynomial
identities. The exact graph is used only for the later transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


theorem center_deriv (x : ℝ) : HasDerivAt center (x+Affine.H x) x := by
  have h := hasDerivAt_id' x
  unfold center Affine.H
  convert (((h.pow 2).const_mul (3/2)).add ((h.pow 3).const_mul (9/4))).sub
    ((h.pow 4).const_mul (683/4)) using 1
  norm_num
  ring

theorem poly_jet (x : ℝ) :
    polynomial (node x) = P x 0 ∧ dx polynomial (node x) = Px x 0-(x+Affine.H x)*Pe x 0 ∧
    de polynomial (node x) = Pe x 0 := by
  refine ⟨by simp [polynomial,node],?_,?_⟩
  · have h := (dx_deriv (r := x) (η := center x) (polynomial_analytic _)).unique
      (diff_P (hasDerivAt_id' x) ((center_deriv x).const_sub (center x)))
    simp only [sub_self,mul_one] at h
    rw [node,h]
    ring
  have h := (de_deriv (r := x) (η := center x) (polynomial_analytic _)).unique
    (diff_P (hasDerivAt_const _ x) ((hasDerivAt_id' (center x)).sub_const (center x)))
  simpa [node] using h

theorem node_point (x z : ℝ) : point (node x) z = (x,S x,z) := by
  simp [node,point,center_id]

theorem poly_residual (x : ℝ) :
    residual false polynomial (node x) = wm x 0 ∧ residual true polynomial (node x) = wp x 0 := by
  obtain ⟨h,hx,hy⟩ := poly_jet x
  simp only [residual,node_point,h,hx,hy,Z,G,fields,wm,wp,ep,em,den]
  constructor <;> ring

theorem poly_sum (x : ℝ) :
    residual true polynomial (node x)+residual false polynomial (node x) = x^8*lift0 x := by
  rw [(poly_residual x).1,(poly_residual x).2]
  simpa using sum_exact x 0

theorem lift_expansion :
    Expansion 0 id 9 (fun x => x^8*lift0 x) (fun x => -369589791/1120*x^8) := by
  have h : AnalyticAt ℝ lift0 0 := by unfold lift0; fun_prop
  refine ⟨dslope lift0 0,h.choose_spec.dslope_fslope.analyticAt,?_⟩
  filter_upwards with x
  have he : x*dslope lift0 0 x = lift0 x-lift0 0 := by simpa using sub_smul_dslope lift0 0 x
  rw [jet.1] at he
  simp only [id_eq]
  linear_combination -x^8*he

theorem poly_minus :
    Expansion 0 id 9 (residual false polynomial ∘ node) (fun _ => 0) := by
  refine ⟨fun x => R0 x 0,by unfold R0; fun_prop,?_⟩
  filter_upwards with x
  simp [(poly_residual x).1,wm_exact]

theorem poly_plus :
    Expansion 0 id 9 (residual true polynomial ∘ node) (fun x => -369589791/1120*x^8) := by
  refine Expansion.chain (b := fun x => x^8*lift0 x) ?_ lift_expansion
  obtain ⟨w,hw,h⟩ := poly_minus
  refine ⟨fun x => -w x,hw.neg,?_⟩
  filter_upwards [h] with x hx
  simp only [Function.comp_apply,zero_add] at hx ⊢
  linarith only [poly_sum x,hx]

end Switching.Two.Affine.Graph
