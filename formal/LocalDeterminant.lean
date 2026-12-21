module
public import MCSSStatementBase

public import LocalCentered
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! The Jacobian in the variable durations is analytic, including
at the zero shift and at zero durations. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F G : Action (X × U) E} {t : X} {a : U}

def point (p : ℝ × X) (u : U) : ℝ × (X × U) × E := (p.1,(p.2,u),0)

def columns (F : Action (X × U) E) (p : ℝ × X) :=
  fderiv ℝ (F ∘ point p) 0

lemma column {p : ℝ × X} (h : AnalyticAt ℝ F (point p 0)) (v : U) :
    columns F p v = fderiv ℝ F (point p 0) (0,(0,v),0) := by
  let L : U →L[ℝ] ℝ × (X × U) × E :=
    (0 : U →L[ℝ] ℝ).prod (((0 : U →L[ℝ] X).prod (.id ℝ U)).prod 0)
  have hd : HasFDerivAt (point p) L 0 :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_const _ _).prodMk
      (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _))
  rw [columns,(h.differentiableAt.hasFDerivAt.comp 0 hd).fderiv]
  rfl

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

def jac (e : E ≃ₗ[ℝ] U) (F : Action (X × U) E) (p : ℝ × X) : ℝ :=
  LinearMap.det (e.toLinearMap.comp (columns F p).toLinearMap)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ E] in
lemma jac_iff (e : E ≃ₗ[ℝ] U) (F : Action (X × U) E) (p : ℝ × X) :
    jac e F p ≠ 0 ↔ Function.Injective (columns F p) := by
  rw [jac,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  exact ⟨fun h a b hab => h (congrArg e hab),fun h => e.injective.comp h⟩

lemma analytic_det {A : X → U →ₗ[ℝ] U} {x : X} (h : ∀ v, AnalyticAt ℝ (fun t => A t v) x) :
    AnalyticAt ℝ (fun t => (A t).det) x := by
  let b := Module.finBasis ℝ U
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  refine Finset.analyticAt_fun_prod (f := fun i p => (b.repr (A p (b i))) (σ i)) Finset.univ ?_
  intro i _
  exact ((b.coord (σ i)).toContinuousLinearMap.analyticAt _).comp (h (b i))

lemma jac_analytic (e : E ≃ₗ[ℝ] U) (hf : AnalyticAt ℝ F 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × X), AnalyticAt ℝ (jac e F) p := by
  have hp (z) : AnalyticAt ℝ (fun p : ℝ × X => point (E := E) p (0:U)) z :=
    (analytic_fst _).prod (((analytic_snd _).prod analyticAt_const).prod analyticAt_const)
  have hh := (lim_zero (hp 0).continuousAt rfl).eventually hf.eventually_analyticAt
  filter_upwards [eventually_eventually_nhds.mpr hh] with p h
  apply analytic_det (A := fun t => e.toLinearMap.comp (columns F t).toLinearMap)
  intro v
  have ha := analytic_eval (h.self_of_nhds.fderiv.comp_of_eq (hp p) rfl)
    (analyticAt_const (v := ((0:ℝ),((0:X),v),(0:E))))
  exact (e.toLinearMap.toContinuousLinearMap.analyticAt _ |>.comp ha).congr
    (h.mono fun _ h => congrArg e (column h v).symm)

end Switching.Access
