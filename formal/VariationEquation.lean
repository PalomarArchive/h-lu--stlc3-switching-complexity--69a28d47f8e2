module
public import MCSSStatementBase

public import VariationIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! An implicit equation with scale, starting point, and duration as
parameters. Only the derivative with respect to the unknown path must
be inverted. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Two.Variation
open Set Filter Metric MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


abbrev Param (E : Type) := ℝ × E × ℝ
abbrev Domain (E : Type) [TopologicalSpace E] := Param E × Curve E

def input : Domain E →L[ℝ] Curve (ℝ × E) :=
  tag.comp (((ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (Param E) (Curve E))).prod
    (ContinuousLinearMap.snd ℝ (Param E) (Curve E)))

def initial : Domain E →L[ℝ] Curve E :=
  flat.comp ((ContinuousLinearMap.fst ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (E × ℝ)).comp (ContinuousLinearMap.fst ℝ (Param E) (Curve E))))

def duration : Domain E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (E × ℝ)).comp (ContinuousLinearMap.fst ℝ (Param E) (Curve E)))

def equation (f : ℝ × E → E) (z : Domain E) : Curve E :=
  z.2 - initial z - duration z • accumulate (along f (input z))

omit [CompleteSpace E] in
@[simp] theorem input_apply (z : Domain E) (i : UnitTime) :
    input z i = (z.1.1,z.2 i) := rfl

omit [CompleteSpace E] in
@[simp] theorem initial_apply (z : Domain E) (i : UnitTime) :
    initial z i = z.1.2.1 := rfl

omit [CompleteSpace E] in
@[simp] theorem duration_apply (z : Domain E) : duration z = z.1.2.2 := rfl

variable {f : ℝ × E → E} {z : Domain E}

def step (A : Curve ((ℝ × E) →L[ℝ] E)) (h : ℝ) : Curve E →L[ℝ] Curve E :=
  h • accumulate.comp ((multiply A).comp (tag.comp (ContinuousLinearMap.inr ℝ ℝ (Curve E))))

theorem strict (ha : ∀ i, AnalyticAt ℝ f (input z i)) :
    ∃ L : Domain E →L[ℝ] Curve E, HasStrictFDerivAt (equation f) L z ∧
      ∀ v : Curve E, L (0,v) = v-step (pointwise ha) z.1.2.2 v := by
  have hs := (along_strict ha).comp z (input (E := E)).hasStrictFDerivAt
  have ht := (duration (E := E)).hasStrictFDerivAt.smul ((accumulate (E := E)).hasStrictFDerivAt.comp z hs)
  have hz := (hasStrictFDerivAt_snd.sub (initial (E := E)).hasStrictFDerivAt).sub ht
  refine ⟨_,hz,?_⟩
  intro v
  change v - flat (0:E) - (z.1.2.2 • accumulate (multiply (pointwise ha) (tag (0,v))) +
    (0:ℝ) • accumulate (along f (input z))) = _
  simp [step]


theorem solve (ha : ∀ i, AnalyticAt ℝ f (input z i)) (hz : equation f z = 0)
    (hc : let A := step (pointwise ha) z.1.2.2
          ∀ v, A (A (A v)) = 0) :
    ∃ (Y : Param E → Curve E) (B : Param E →L[ℝ] Curve E),
      HasStrictFDerivAt Y B z.1 ∧ Y z.1 = z.2 ∧ ∀ᶠ q in 𝓝 z.1,
        equation f (q,Y q) = 0 ∧ ∀ i, AnalyticAt ℝ f (q.1,Y q i) := by
  obtain ⟨L,hL,h⟩ := strict ha
  have hI := invertible_of_cube (L.comp (ContinuousLinearMap.inr ℝ (Param E) (Curve E)))
    (step (pointwise ha) z.1.2.2) h hc
  let Y := hL.implicitFunctionOfProdDomain hI
  have hY := hL.hasStrictFDerivAt_implicitFunctionOfProdDomain hI
  have he : Y z.1 = z.2 :=
    (hL.eventually_apply_eq_iff_implicitFunctionOfProdDomain hI).self_of_nhds.mp rfl
  have ht : Tendsto (fun q => (q,Y q)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds (hL.tendsto_implicitFunctionOfProdDomain hI)
  have hi := ((input (E := E)).continuous.continuousAt (x := z)).tendsto.comp ht
  refine ⟨Y,_,hY,he,?_⟩
  filter_upwards [hL.eventually_apply_implicitFunctionOfProdDomain hI,
    hi.eventually (eventually_analytic ha)] with q hq hq'
  exact ⟨hq.trans hz,hq'⟩

end Switching.Two.Variation
