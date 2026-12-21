module
public import MCSSStatementBase

public import AccessibleLift

@[expose] public section

/-! A transverse field increases the dimension of an immersed
endpoint patch. Analyticity and injectivity persist for strictly positive
last durations. The derivative at duration zero is only a calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

variable [FiniteDimensional ℝ E]

structure Ready (F : E → E) (x : E) : Prop where
  field : AnalyticAt ℝ F x
  analytic : AnalyticAt ℝ (flow F) (0,x)
  starts : ∀ᶠ y in 𝓝 x, flow F (0,y) = y
  velocity : HasDerivAt (fun t => flow F (t,x)) (F x) 0
  arcs : ∀ᶠ p in 𝓝 ((0:ℝ),x), 0 < p.1 → ∃ s : Arc F p.2 (flow F p), s.h = p.1

theorem ready_near (hf : AnalyticAt ℝ F 0) : ∀ᶠ x in 𝓝 0, Ready F x := by
  have ht : Tendsto (fun x : E => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hf.eventually_analyticAt,ht.eventually (flow_analytic hf).eventually_analyticAt,
    eventually_eventually_nhds.mpr (flow_start hf),ht.eventually (flow_deriv hf),
    ht.eventually (eventually_eventually_nhds.mpr (flow_forward hf))] with x h₀ ha hs hd hu
  rw [hs.self_of_nhds] at hd
  exact ⟨h₀,ha,hs,hd,hu⟩

def extra (P : U → E) (F : E → E) (z : ℝ × U) := flow F (z.1,P z.2)

theorem Ready.extra_analytic (h : Ready F (P a)) (hp : AnalyticAt ℝ P a) :
    AnalyticAt ℝ (extra P F) (0,a) :=
  h.analytic.comp_of_eq ((analytic_fst _).prod (hp.comp_of_eq (analytic_snd _) rfl)) rfl

theorem extra_deriv (h : Ready F (P a)) (hp : AnalyticAt ℝ P a) (t : ℝ) (v : U) :
    fderiv ℝ (extra P F) (0,a) (t,v) = t • F (P a) + fderiv ℝ P a v := by
  let Q := extra P F
  let D := fderiv ℝ Q (0,a)
  have hd : HasFDerivAt Q D (0,a) := (h.extra_analytic hp).differentiableAt.hasFDerivAt
  have h₁ : D (1,0) = F (P a) :=
    (hd.comp_hasDerivAt_of_eq (0:ℝ)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ a)) rfl).unique h.velocity
  let I := ContinuousLinearMap.inr ℝ ℝ U
  have he : Q ∘ I =ᶠ[𝓝 a] P := hp.continuousAt.tendsto.eventually h.starts
  have h₂ : D (0,v) = fderiv ℝ P a v :=
    DFunLike.congr_fun ((hd.comp a I.hasFDerivAt).fderiv.symm.trans he.fderiv_eq) v
  change D (t,v) = _
  rw [show (t,v) = t • ((1:ℝ),(0:U)) + (0,v) by simp,map_add,map_smul,h₁,h₂]

theorem extra_injective (h : Ready F (P a)) (hp : AnalyticAt ℝ P a)
    (hi : Function.Injective (fderiv ℝ P a))
    (hn : ¬∃ v, fderiv ℝ P a v = F (P a)) :
    Function.Injective (fderiv ℝ (extra P F) (0,a)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,v⟩ he
  rw [extra_deriv h hp] at he
  by_cases ht : t = 0
  · rw [ht,zero_smul,zero_add] at he
    exact Prod.ext ht (hi (he.trans (map_zero _).symm))
  apply False.elim
  apply hn
  refine ⟨t⁻¹ • (-v),?_⟩
  rw [map_smul,map_neg,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ ht]

omit [FiniteDimensional ℝ E] in
theorem nearby_injective [FiniteDimensional ℝ U] (hp : AnalyticAt ℝ P a)
    (hi : Function.Injective (fderiv ℝ P a)) [CompleteSpace E] :
    ∀ᶠ u in 𝓝 a, Function.Injective (fderiv ℝ P u) :=
  hp.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds hi)

end Switching.Access
