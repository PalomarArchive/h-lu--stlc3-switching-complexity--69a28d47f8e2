module

public import AuxSeed.MatrixInverse

@[expose] public section

/-! Differentiate the signed coordinate map. Its derivative, after
multiplication by exp(r M₋), has the three columns of Appendix B. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {r η w : ℝ → ℝ} {a b c t : ℝ} {q v : State} {i : Fin 4}

def columns (η w a b c : ℝ) : Col :=
  ![0,base η w*a,b-dy η w*a,c+fp η*b-dz η w*a]

theorem columns_eq (η w a b c : ℝ) :
    columns η w a b c = a • ((-minus) *ᵥ Q η w) + ![0,0,b,c+fp η*b] := by
  funext i
  fin_cases i <;> norm_num [columns,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
    minus,Q,base,dy,dz] <;> ring

theorem mul_columns (M : Mat) (η w a b c : ℝ) (i : Fin 4) :
    (M *ᵥ columns η w a b c) i = read (a • (M * -minus)) i η w +
      (b*M i 2+(c+fp η*b)*M i 3) := by
  rw [columns_eq,mulVec_add,mulVec_smul,mulVec_mulVec,← Matrix.smul_mulVec,Pi.add_apply,column]
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem row_deriv (hr : HasDerivAt r a t) (he : HasDerivAt η b t)
    (hw : HasDerivAt w c t) (i : Fin 4) :
    HasDerivAt (fun s => read (inverse (r s)) i (η s) (w s))
      ((inverse (r t) *ᵥ columns (η t) (w t) a b c) i) t := by
  have hm : HasDerivAt inverse (inverse (r t) * -minus) (r t) :=
    hasDerivAt_exp_smul_const (-minus) _
  have hA := hm.scomp t hr
  have hd := ((entry hA i 0).add (he.mul (entry hA i 2))).add
    ((hw.add ((f_deriv _).comp _ he)).mul (entry hA i 3))
  rw [mul_columns]
  unfold read
  convert hd using 1
  · rfl
  simp only [Function.comp_apply, Pi.add_apply]
  ring

def speed (q v : State) : State :=
  let h := inverse q.1 *ᵥ columns q.2.1 q.2.2 v.1 v.2.1 v.2.2
  (h 1,h 2,h 3)

theorem chart_deriv {p : ℝ → State} (h : HasDerivAt p v t) :
    HasDerivAt (chart ∘ p) (speed (p t) v) t := by
  have hx := px.hasFDerivAt.comp_hasDerivAt _ h
  have hy := py.hasFDerivAt.comp_hasDerivAt _ h
  have hz := pz.hasFDerivAt.comp_hasDerivAt _ h
  exact (row_deriv hx hy hz 1).prodMk ((row_deriv hx hy hz 2).prodMk (row_deriv hx hy hz 3))

theorem line_deriv (q v : State) : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)

theorem chart_action (q v : State) : fderiv ℝ chart q v = speed q v := by
  have hd := chart_deriv (line_deriv q v)
  have h := (analytic_chart (q+(0:ℝ) • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (line_deriv q v)
  simpa using h.unique hd

@[simp] theorem chart_slice (η w : ℝ) : chart (0,η,w) = (0,η,w+f η) := by
  norm_num [chart,space,read,Matrix.one_apply]

@[simp] theorem chart_axis (w : ℝ) : chart (0,0,w) = (0,0,w) := by simp [f]

theorem chart_tangent : Tangent chart := by
  refine ⟨chart_axis 0,analytic_chart _,?_⟩
  have h : fderiv ℝ chart 0 = ContinuousLinearMap.id ℝ State := by
    apply ContinuousLinearMap.ext
    intro v
    rw [chart_action]
    norm_num [speed,columns,base,dy,dz,f,fp]
  rw [← h]
  exact (analytic_chart _).differentiableAt.hasFDerivAt


def change (q : State) := ((chart q).1,q.2)
@[simp] theorem change_slice (η w : ℝ) : change (0,η,w) = (0,η,w) := by simp [change]

theorem analytic_change (q : State) : AnalyticAt ℝ change q :=
  ((px.analyticAt _).comp (analytic_chart q)).prod
    ((ContinuousLinearMap.snd ℝ ℝ Plane).analyticAt q)

theorem derivative_change (q v : State) :
    fderiv ℝ change q v = ((speed q v).1,v.2) := by
  have hc := (analytic_chart q).differentiableAt.hasFDerivAt
  have hd := hc.fst.prodMk ((ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt (x := q))
  change fderiv ℝ (fun p : State => ((chart p).1,p.2)) q v = _
  erw [hd.fderiv]
  change ((fderiv ℝ chart q v).1,v.2) = _
  rw [chart_action]

theorem change_tangent : Tangent change := by
  refine ⟨change_slice 0 0,analytic_change _,?_⟩
  have h : fderiv ℝ change 0 = ContinuousLinearMap.id ℝ State := by
    apply ContinuousLinearMap.ext
    intro v
    rw [derivative_change,← chart_action,chart_tangent.deriv.fderiv]
    rfl
  rw [← h]
  exact (analytic_change _).differentiableAt.hasFDerivAt

end ProofSeedSwitching.Two.Affine.Flow
