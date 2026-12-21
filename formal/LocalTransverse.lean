module
public import MCSSStatementBase

public import LocalInvariant
public import LocalUnique

@[expose] public section

/-! An immersed analytic patch through zero of dimension below
that of the state cannot be tangent to all reversed fields under STLC. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

variable [Finite ι] [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ U] in
lemma defect_estimate {Q : E → U} (hV : Regular V)
    (hp : AnalyticAt ℝ P 0) (hp₀ : P 0 = 0)
    (hq : AnalyticAt ℝ Q 0) (hq₀ : Q 0 = 0)
    (hg : AnalyticAt ℝ G 0) (h : ∀ x, G x = x-P (Q x))
    (he : ∀ᶠ u in 𝓝 0, G (P u) = 0)
    (ht : ∀ i, ∀ᶠ u in 𝓝 0, ∃ v, fderiv ℝ P u v = (-V) i (P u)) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 0, Estimate V G C x := by
  have h₁ := lim_zero hp.continuousAt hp₀
  have h₂ := lim_zero hq.continuousAt hq₀
  have h₃ (i : ι) : ∀ᶠ u in 𝓝 0, fderiv ℝ G (P u) (V i (P u)) = 0 := by
    filter_upwards [hp.eventually_analyticAt,h₁.eventually hg.eventually_analyticAt,
      eventually_eventually_nhds.mpr he,ht i] with u hp hg he hu
    obtain ⟨v,hv⟩ := hu
    have hj : HasFDerivAt (G ∘ P) (0 : U →L[ℝ] E) u :=
      (hasFDerivAt_const (0:E) u).congr_of_eventuallyEq he
    have hk := DFunLike.congr_fun
      ((hg.differentiableAt.hasFDerivAt.comp u hp.differentiableAt.hasFDerivAt).unique hj) v
    simpa only [ContinuousLinearMap.comp_apply,hv,Pi.neg_apply,map_neg,
      zero_apply,neg_eq_zero] using hk
  have hb (i : ι) : ∀ᶠ C : ℝ in atTop, ∀ᶠ x in 𝓝 (0:E),
      ‖fderiv ℝ G x (V i x)‖ ≤ C*‖G x‖ := by
    have hx := analytic_eval hg.fderiv (hV i)
    obtain ⟨K,U,hU,hK⟩ := (hx.contDiffAt (n := 1)).exists_lipschitzOnWith
    filter_upwards [eventually_ge_atTop (K:ℝ)] with C hC
    filter_upwards [hU,h₂.eventually (h₁.eventually hU),h₂.eventually (h₃ i)] with x hu hv hs
    simpa only [hs,sub_zero,h x] using (hK.norm_sub_le hu hv).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  obtain ⟨C,hC,hb⟩ := bound_eventually (P := fun C x =>
    ∀ i, ‖fderiv ℝ G x (V i x)‖ ≤ C*‖G x‖) (l := 𝓝 (0:E)) (by
      simp only [eventually_all]
      exact hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [hg.eventually_analyticAt,hb] with x ha hx
  exact ⟨ha.differentiableAt,hx⟩

theorem transverse (hV : Regular V) (hs : Low.STLC V)
    (hp : AnalyticAt ℝ P 0) (h₀ : P 0 = 0) (hi : Function.Injective (fderiv ℝ P 0))
    (hd : Module.finrank ℝ U < Module.finrank ℝ E) :
    ∃ᶠ u in 𝓝 0, ∃ i, ¬∃ v, fderiv ℝ P u v = (-V) i (P u) := by
  by_contra hh
  rw [not_frequently] at hh
  push Not at hh
  obtain ⟨Q,hQ,he⟩ := chart_left hp hi
  have hq := he.self_of_nhds
  rw [h₀] at hQ hq
  let G := fun x => x-P (Q x)
  have hg : AnalyticAt ℝ G 0 := (analyticAt_id.sub (hp.comp_of_eq hQ hq))
  have he' : ∀ᶠ u in 𝓝 0, G (P u) = 0 :=
    he.mono fun _ h => sub_eq_zero.mpr (congrArg P h.symm)
  obtain ⟨C,hC,h⟩ := defect_estimate hV hp h₀ hQ hq hg (fun _ => rfl) he'
    (eventually_all.mp hh)
  have hr := conserved hV hs (G := G) (by simp [G,hq,h₀]) hC h
  have h' : P ∘ Q =ᶠ[𝓝 0] id := hr.mono fun _ h => (sub_eq_zero.mp h).symm
  have hf : HasFDerivAt P (fderiv ℝ P 0) (Q 0) := by
    rw [hq]; exact hp.differentiableAt.hasFDerivAt
  have hj := (hf.comp 0 hQ.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq h')
  have hu : Function.Surjective (fderiv ℝ P 0).toLinearMap :=
    fun x => ⟨fderiv ℝ Q 0 x,DFunLike.congr_fun hj x⟩
  exact hd.not_ge (LinearMap.finrank_le_finrank_of_surjective hu)

end Switching.Access
