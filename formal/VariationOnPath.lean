module
public import MCSSStatementBase

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-! Local superposition on a compact time interval. The field need only
be analytic along the given reference curve. We obtain strict Fréchet
differentiability in the uniform norm, including all parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Switching.Two.Variation
open Set Filter Metric
open scoped Topology

variable {I E V : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]


def multiply (A : C(I, E →L[ℝ] V)) : C(I,E) →L[ℝ] C(I,V) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => A i (x i), A.continuous.clm_apply x.continuous⟩
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
    ‖A‖ (by
      intro x
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro i
      exact ((A i).le_opNorm (x i)).trans
        (mul_le_mul (A.norm_coe_le_norm _) (x.norm_coe_le_norm _) (norm_nonneg (x i)) (norm_nonneg A)))

@[simp] theorem multiply_apply (A : C(I,E →L[ℝ] V)) (x : C(I,E)) (i : I) :
    multiply A x i = A i (x i) := rfl

open Classical in
def along (f : E → V) (x : C(I,E)) : C(I,V) :=
  if h : Continuous (f ∘ x) then ⟨f ∘ x, h⟩ else 0

omit [CompactSpace I] [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem along_eq {f : E → V} {x : C(I,E)} (h : ∀ i, ContinuousAt f (x i)) (i : I) :
    along f x i = f (x i) := by
  have hh : Continuous (f ∘ x) := continuous_iff_continuousAt.mpr fun j =>
    (h j).comp x.continuous.continuousAt
  rw [along,dite_eq_left hh]
  rfl

theorem compact_uniform {X : Type} [TopologicalSpace X] {x : X} {P : X → I → Prop}
    (h : ∀ i, ∀ᶠ z : X × I in 𝓝 (x,i), P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ i, P y i := by
  have hh := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x) (P := P)
    fun i _ => h i
  simpa using hh

variable [CompleteSpace V] {f : E → V} {x : C(I,E)}

theorem eventually_analytic (h : ∀ i, AnalyticAt ℝ f (x i)) :
    ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ f (y i) := by
  apply compact_uniform
  intro i
  exact (continuous_eval.continuousAt (x := (x,i))).tendsto.eventually
    (h i).eventually_analyticAt

def pointwise (h : ∀ i, AnalyticAt ℝ f (x i)) : C(I,E →L[ℝ] V) :=
  ⟨fun i => fderiv ℝ f (x i), continuous_iff_continuousAt.mpr fun i =>
    (h i).fderiv.continuousAt.comp x.continuous.continuousAt⟩


theorem local_bound {p : E} (h : AnalyticAt ℝ f p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 ((p,p),p), ‖f z.1.1-f z.1.2-fderiv ℝ f z.2 (z.1.1-z.1.2)‖ ≤
      ε * ‖z.1.1-z.1.2‖ := by
  have e := half_pos he
  have h₁ := Asymptotics.isLittleO_iff.mp h.hasStrictFDerivAt.isLittleO e
  have h₂ := h.fderiv.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ e)
  filter_upwards [(continuous_fst.continuousAt (x := ((p,p),p))).tendsto.eventually h₁,
    (continuous_snd.continuousAt (x := ((p,p),p))).tendsto.eventually h₂] with z hz hu
  rw [dist_eq_norm] at hu
  have hv := (fderiv ℝ f z.2 - fderiv ℝ f p).le_of_opNorm_le hu.le (z.1.1-z.1.2)
  change ‖f z.1.1-f z.1.2-fderiv ℝ f p (z.1.1-z.1.2)‖ ≤ ε/2 * ‖z.1.1-z.1.2‖ at hz
  rw [show f z.1.1-f z.1.2-fderiv ℝ f z.2 (z.1.1-z.1.2) =
    (f z.1.1-f z.1.2-fderiv ℝ f p (z.1.1-z.1.2)) -
      (fderiv ℝ f z.2 - fderiv ℝ f p) (z.1.1-z.1.2) by
    rw [sub_apply]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add hz hv).trans_eq (by ring))

theorem along_strict (h : ∀ i, AnalyticAt ℝ f (x i)) :
    HasStrictFDerivAt (along f) (multiply (pointwise h)) x := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have hh : ∀ᶠ y : C(I,E) × C(I,E) in 𝓝 (x,x), ∀ i,
      ‖f (y.1 i)-f (y.2 i)-fderiv ℝ f (x i) (y.1 i-y.2 i)‖ ≤ ε*‖y.1 i-y.2 i‖ := by
    apply compact_uniform
    intro i
    have hc : Continuous (fun z : (C(I,E) × C(I,E)) × I => ((z.1.1 z.2,z.1.2 z.2),x z.2)) :=
      ((continuous_fst.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.eval continuous_snd)).prodMk (x.continuous.comp continuous_snd)
    exact (hc.continuousAt (x := ((x,x),i))).tendsto.eventually (local_bound (h i) he)
  filter_upwards [hh,(continuous_fst.continuousAt (x := (x,x))).tendsto.eventually (eventually_analytic h),
    (continuous_snd.continuousAt (x := (x,x))).tendsto.eventually (eventually_analytic h)] with y hy h₁ h₂
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  simp only [ContinuousMap.sub_apply,multiply_apply,
    along_eq (fun j => (h₁ j).continuousAt),along_eq (fun j => (h₂ j).continuousAt)]
  exact (hy i).trans (mul_le_mul_of_nonneg_left ((y.1-y.2).norm_coe_le_norm i) he.le)

end Switching.Two.Variation
