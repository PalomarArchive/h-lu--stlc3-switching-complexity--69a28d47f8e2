module
public import MCSSStatementBase

public import MatrixSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-! A continuous quotient of an analytic germ by a power is analytic.
We apply this to the *same* remainders supplied by Taylor's theorem.
In particular they can be differentiated in a curve parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics


theorem exact_dslope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ → E} (ha : AnalyticAt ℝ A 0) (hb : ContinuousAt B 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), A x = x • B x) :
    B =ᶠ[𝓝 (0:ℝ)] dslope A 0 := by
  have h₀ : A 0 = 0 := by simpa using h.self_of_nhds
  have hs := ha.choose_spec.dslope_fslope.analyticAt
  have he : B =ᶠ[𝓝[≠] (0:ℝ)] dslope A 0 := by
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with x hx hh
    have hx' : x ≠ 0 := hx
    apply smul_right_injective E hx'
    simpa [h₀,hh] using (sub_smul_dslope A 0 x).symm
  have hlim := tendsto_nhds_unique (hb.tendsto.mono_left nhdsWithin_le_nhds)
    ((hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  filter_upwards [h] with x hx
  rcases eq_or_ne x 0 with rfl|hne
  · exact hlim
  apply smul_right_injective E hne
  simpa [h₀,hx] using (sub_smul_dslope A 0 x).symm

theorem analytic_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ → E} {n : ℕ} (ha : AnalyticAt ℝ A 0) (hb : ContinuousAt B 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), A x = x^n • B x) :
    AnalyticAt ℝ B 0 := by
  induction n generalizing A with
  | zero => apply ha.congr; simpa [Filter.EventuallyEq] using h
  | succ n ih =>
    have h₁ : ContinuousAt (fun x => x^n • B x) 0 := (continuousAt_id.pow _).smul hb
    have h₂ := exact_dslope ha h₁ (by simpa only [pow_succ',mul_smul] using h)
    exact ih ha.choose_spec.dslope_fslope.analyticAt h₂.symm

theorem analytic_polyB (r : ℝ) : AnalyticAt ℝ polyB r := by unfold polyB; fun_prop
theorem analytic_polyC (r : ℝ) : AnalyticAt ℝ polyC r := by unfold polyC; fun_prop

theorem analyticB :
    ∃ g : ℝ → Mat, AnalyticAt ℝ g 0 ∧ ∀ r, pulled r = polyB r + r^9 • g r := by
  obtain ⟨g,hg,he⟩ := polyB_tail
  refine ⟨g,analytic_remainder (n := 9) ((analytic_pulled 0).sub (analytic_polyB 0)) hg ?_,he⟩
  exact .of_forall fun r => by simp only [Pi.sub_apply,he r,add_sub_cancel_left]

theorem analyticC :
    ∃ g : ℝ → Mat, AnalyticAt ℝ g 0 ∧ ∀ r, inverse r = polyC r + r^9 • g r := by
  obtain ⟨g,hg,he⟩ := polyC_tail
  refine ⟨g,analytic_remainder (n := 9) ((analytic_inverse 0).sub (analytic_polyC 0)) hg ?_,he⟩
  exact .of_forall fun r => by simp only [Pi.sub_apply,he r,add_sub_cancel_left]

end Switching.Two.Affine.Flow
