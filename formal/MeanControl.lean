module
public import MCSSStatementBase

public import MeanCell

@[expose] public section

/-! Bounded measurable inputs in the integral formulation, with
bounds only almost everywhere. The two cell durations are the actual
integrals of 1−p and p on that cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

open MeasureTheory

def velocity (V : Fields Bool E) (u : ℝ → ℝ) (x : ℝ → E) (t : ℝ) :=
  avg (u t) (V false (x t)) (V true (x t))

def measurableEnds (V : Fields Bool E) (S : ℝ) : Set E :=
  {q | ∃ (u : ℝ → ℝ) (x : ℝ → E), AEMeasurable u (volume.restrict (Icc 0 S)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 S), u t ∈ Icc (0:ℝ) 1) ∧
    ContinuousOn x (Icc 0 S) ∧ x 0 = 0 ∧ x S = q ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ S →
      x b - x a = ∫ t in a..b, velocity V u x t}

variable {u : ℝ → ℝ}

theorem unit_integrable (hab : a ≤ b)
    (hu : AEMeasurable u (volume.restrict (Icc a b)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h := Measure.restrict_mono_set (μ := volume) (Ioc_subset_Icc_self (a := a) (b := b))
  apply IntegrableOn.of_bound ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top) (hu.mono_measure h).aestronglyMeasurable 1
  filter_upwards [hb.filter_mono (ae_mono h)] with t ht
  rw [Real.norm_of_nonneg ht.1]
  exact ht.2

theorem measurable_cell [CompleteSpace E] (hv : ∀ i, Continuous (V i)) (hab : a ≤ b)
    (hu : AEMeasurable u (volume.restrict (Icc a b)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Icc (0:ℝ) 1)
    (hx : ContinuousOn x (Icc a b))
    (he : x b - x a = ∫ t in a..b, velocity V u x t) : Cell V x a b := by
  have h₁ := unit_integrable hab hu hb
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  have h₂ := hc.sub h₁
  have him : ContinuousOn x (uIcc a b) := by rwa [uIcc_of_le hab]
  have hi : IntervalIntegrable (velocity V u x) volume a b :=
    (h₂.smul_continuousOn ((hv false).comp_continuousOn him)).add
      (h₁.smul_continuousOn ((hv true).comp_continuousOn him))
  refine ⟨∫ t in a..b, 1-u t,∫ t in a..b, u t,?_,?_,?_,?_⟩
  · exact intervalIntegral.integral_nonneg_of_ae_restrict hab
      (hb.mono fun _ h => sub_nonneg.mpr h.2)
  · exact intervalIntegral.integral_nonneg_of_ae_restrict hab (hb.mono fun _ h => h.1)
  · rw [intervalIntegral.integral_sub hc h₁,sub_add_cancel,intervalIntegral.integral_const,
      smul_eq_mul,mul_one]
  intro A B D hd
  have hA := h₂.smul_continuousOn (continuousOn_const (c := A))
  have hB := h₁.smul_continuousOn (continuousOn_const (c := B))
  rw [he,← intervalIntegral.integral_smul_const,← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_add hA hB,← intervalIntegral.integral_sub hi (hA.add hB)]
  have hn : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      ‖velocity V u x t - ((1-u t) • A+u t • B)‖ ≤ D := by
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hb] with t ht hm
    have hm' := Ioc_subset_Icc_self hm
    exact avg_bound (ht hm') _ _ _ _ (hd _ hm').1 (hd _ hm').2
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hn

theorem measurable_run [CompleteSpace E] (hv : ∀ i, Continuous (V i)) (hs : 0 ≤ S)
    (hq : q ∈ measurableEnds V S) :
    ∃ x, Run V x S ∧ x 0 = 0 ∧ x S = q := by
  obtain ⟨u,x,hu,hb,hx,h₀,he,hi⟩ := hq
  refine ⟨x,⟨hs,hx,?_⟩,h₀,he⟩
  intro a b ha hab h
  have hm := Measure.restrict_mono_set (μ := volume) (Icc_subset_Icc ha h)
  exact measurable_cell hv hab (hu.mono_measure hm) (hb.filter_mono (ae_mono hm))
    (hx.mono (Icc_subset_Icc ha h)) (hi a b ha hab h)

end Switching.Relax
