module
public import MCSSStatementBase

public import SampleReplay
public import CertificateReturn

@[expose] public section

/-! The final three matrix exponentials and the three Jacobian columns,
in the physical order +, -, +. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

open Two Two.Affine Physical
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}

variable {M : Op} {U : Entries}

def product (t : State) : Mat := E plus t.2.2 * E minus t.2.1 * E plus t.1
def endpoint (v : Col) (t : State) : State := state (right v (product t))

def columns (t : State) : Fin 3 → Mat :=
  ![E plus t.2.2 * E minus t.2.1 * (plus * E plus t.1),
    E plus t.2.2 * (minus * E minus t.2.1) * E plus t.1,
    plus * E plus t.2.2 * E minus t.2.1 * E plus t.1]

def jacobian (v : Col) (t : State) (j : Fin 3) := state (right v (columns t j))

theorem analytic_product (t : State) : AnalyticAt ℝ product t :=
  (((analytic plus _).comp (pz.analyticAt t)).mul
    ((analytic minus _).comp (py.analyticAt t))).mul ((analytic plus _).comp (px.analyticAt t))

theorem analytic_endpoint (v : Col) (t : State) : AnalyticAt ℝ (endpoint v) t :=
  (state.analyticAt _).comp (((right v).analyticAt _).comp (analytic_product t))

theorem product_columns (t : State) (i : Fin 3) :
    HasDerivAt (fun u : ℝ => product (t+u • axis i)) (columns t i) 0 := by
  have hd (B : Mat) (s : ℝ) : HasDerivAt (fun u : ℝ => E B (s+u)) (B * E B s) 0 := by
    have h₁ := (dE B (s+0)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add s)
    simpa only [Function.comp_def,add_zero,one_smul] using! h₁
  obtain ⟨x,y,z⟩ := t
  fin_cases i
  · change HasDerivAt (fun u => product ((x,y,z)+u • ((1,0,0) : State)))
      (E plus z * E minus y * (plus * E plus x)) _
    simpa [product] using! (hd plus x).const_mul (E plus z * E minus y)
  · change HasDerivAt (fun u => product ((x,y,z)+u • ((0,1,0) : State)))
      (E plus z * (minus * E minus y) * E plus x) _
    simpa [product] using! ((hd minus y).const_mul (E plus z)).mul_const (E plus x)
  · change HasDerivAt (fun u => product ((x,y,z)+u • ((0,0,1) : State)))
      (plus * E plus z * E minus y * E plus x) _
    simpa [product] using! ((hd plus z).mul_const (E minus y)).mul_const (E plus x)

theorem action (v : Col) (t : State) (i : Fin 3) :
    fderiv ℝ (endpoint v) t (axis i) = jacobian v t i := by
  have hd : HasDerivAt (fun u : ℝ => endpoint v (t+u • axis i)) (jacobian v t i) 0 :=
    state.hasFDerivAt.comp_hasDerivAt _ ((right v).hasFDerivAt.comp_hasDerivAt _
      (product_columns t i))
  have he : HasDerivAt (fun u : ℝ => t+u • axis i) (axis i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add t)
  have h := (analytic_endpoint v (t+(0:ℝ) • axis i)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 he
  simpa using h.unique hd


theorem formulas (v : Col) (t : State) :
    let Z := E plus t.2.2
    let Y := E minus t.2.1
    let X := E plus t.1
    let v₁ := X *ᵥ v
    let v₂ := Y *ᵥ v₁
    let v₃ := Z *ᵥ v₂
    endpoint v t = state v₃ ∧
    fderiv ℝ (endpoint v) t (axis 0) = state (Z *ᵥ Y *ᵥ plus *ᵥ v₁) ∧
    fderiv ℝ (endpoint v) t (axis 1) = state (Z *ᵥ minus *ᵥ v₂) ∧
    fderiv ℝ (endpoint v) t (axis 2) = state (plus *ᵥ v₃) := by
  simp only [action,jacobian,columns,endpoint,product,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,right_apply,mulVec_mulVec,mul_assoc,true_and]
  rfl

def mul (R : Entries) (j : Fin 3) : State →L[ℝ] ℝ :=
  ∑ k, R j k • Certificate.row k

def asOp (R : Entries) : Op := (mul R 0).prod ((mul R 1).prod (mul R 2))

theorem asOp_apply (R : Entries) (x : State) (j : Fin 3) :
    Certificate.row j (asOp R x) = ∑ k, R j k * Certificate.row k x := by
  have h : Certificate.row j (asOp R x) = mul R j x := by fin_cases j <;> rfl
  rw [h,mul,sum_apply]
  rfl

theorem unit_entry (j k : Fin 3) :
    Certificate.row j (axis k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [Certificate.row,axis,px,py,pz]

theorem residual (R : Entries) (v : Col) (t : State) (j k : Fin 3) :
    Certificate.row j (defect (endpoint v) (asOp R) t (axis k)) =
      (if j = k then 1 else 0) -
        ∑ d, R j d * Certificate.row d (jacobian v t k) := by
  rw [defect,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,action,map_sub,unit_entry,asOp_apply]

end Switching.Certificate.Sample
