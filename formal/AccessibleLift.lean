module
public import MCSSStatementBase

public import AccessibleLie

@[expose] public section

/-! A local analytic immersion admits an analytic left inverse.
Differentiating that identity supplies a lift of every tangent vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

theorem chart_left (hp : AnalyticAt ℝ P a)
    (hi : Function.Injective (fderiv ℝ P a)) :
    ∃ Q : E → U, AnalyticAt ℝ Q (P a) ∧ ∀ᶠ u in 𝓝 a, Q (P u) = u := by
  obtain ⟨B,hB⟩ := (fderiv ℝ P a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := B.toContinuousLinearMap
  let e := ContinuousLinearEquiv.refl ℝ U
  have he : L.comp (fderiv ℝ P a) = e.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hB v
  have hd := L.hasFDerivAt.comp a hp.differentiableAt.hasFDerivAt
  rw [he] at hd
  obtain ⟨R,hR,_,_,hr⟩ := analytic_inverse ((L.analyticAt _).comp hp) hd
  exact ⟨R ∘ L,hR.comp_of_eq (L.analyticAt (P a)) rfl,hr⟩

theorem tangent_of_range (hp : AnalyticAt ℝ P a)
    (hi : Function.Injective (fderiv ℝ P a)) (hF : AnalyticAt ℝ F (P a))
    (hr : ∀ᶠ u in 𝓝 a, ∃ v, fderiv ℝ P u v = F (P u)) :
    Tangent P a F := by
  obtain ⟨Q,hQ,h⟩ := chart_left hp hi
  refine ⟨fun u => fderiv ℝ Q (P u) (F (P u)),(analytic_eval hQ.fderiv hF).comp hp,?_⟩
  filter_upwards [hr,eventually_eventually_nhds.mpr h,hp.eventually_analyticAt,
    hp.continuousAt.tendsto.eventually hQ.eventually_analyticAt] with u hu he hp hQ
  obtain ⟨v,hv⟩ := hu
  have hd : HasFDerivAt (Q ∘ P) (ContinuousLinearMap.id ℝ U) u :=
    (hasFDerivAt_id _).congr_of_eventuallyEq he
  have h₁ := (hQ.differentiableAt.hasFDerivAt.comp u hp.differentiableAt.hasFDerivAt).unique hd
  have h₂ : fderiv ℝ Q (P u) (fderiv ℝ P u v) = v := DFunLike.congr_fun h₁ v
  rw [← hv,h₂]

theorem patch_interior (hp : AnalyticAt ℝ P a) (hi : Function.Injective (fderiv ℝ P a))
    (hv : ∀ i, AnalyticAt ℝ (V i) (P a))
    (ht : ∀ i, ∀ᶠ u in 𝓝 a, ∃ v, fderiv ℝ P u v = V i (P u))
    (hr : FullRank V (P a)) {S : Set E} (hs : ∀ᶠ u in 𝓝 a, P u ∈ S) :
    P a ∈ interior S := by
  have he : (fderiv ℝ P a).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨F,hF,rfl⟩ := hr v
    obtain ⟨f,_,hf⟩ := hF.tangent hp hv fun i => tangent_of_range hp hi (hv i) (ht i)
    exact ⟨f a,hf.self_of_nhds.symm⟩
  rw [mem_interior_iff_mem_nhds,← hp.hasStrictFDerivAt.map_nhds_eq_of_surj he]
  exact hs

end Switching.Access
