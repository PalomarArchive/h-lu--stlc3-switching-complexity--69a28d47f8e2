module
public import MCSSStatementBase

public import KawskiBounded
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-! Four-dimensional indefinite integrals and the almost-everywhere differential equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric MeasureTheory
open scoped Topology
variable {A T : ℝ} {f : ℝ → Four} {u : ℝ → ℝ}

lemma ac_pair {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] {x : ℝ → E × G}
    (h₁ : AbsolutelyContinuousOnInterval (fun t => (x t).1) 0 T)
    (h₂ : AbsolutelyContinuousOnInterval (fun t => (x t).2) 0 T) :
    AbsolutelyContinuousOnInterval x 0 T := by
  have h := ((ContinuousLinearMap.inl ℝ E G).lipschitzWith.comp_absolutelyContinuousOnInterval
    h₁).add ((ContinuousLinearMap.inr ℝ E G).lipschitzWith.comp_absolutelyContinuousOnInterval h₂)
  apply h.congr
  intro t _
  simp

lemma primitive_ac (ht : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in (0:ℝ)..t, f r) 0 T := by
  have h (L : Four →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval
      (fun t => L (∫ r in (0:ℝ)..t, f r)) 0 T := by
    have hl : IntervalIntegrable (fun t => L (f t)) volume 0 T :=
      ⟨L.integrable_comp hf.1,L.integrable_comp hf.2⟩
    apply (hl.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).congr
    intro t hh
    rw [uIcc_of_le ht] at hh
    exact L.intervalIntegral_comp_comm (hf.mono_set
      (by rw [uIcc_of_le hh.1,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hh.2))
  let L := ContinuousLinearMap.snd ℝ ℝ State
  exact ac_pair (h (ContinuousLinearMap.fst ℝ ℝ State))
    (ac_pair (h (px.comp L)) (ac_pair (h (py.comp L)) (h (pz.comp L))))

lemma rhs_integrable (ht : 0 ≤ T) (hu : AEMeasurable u (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ r ∂volume.restrict (Icc 0 T), |u r| ≤ A)
    (hc : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable (fun t => rhs (u t) (f t)) volume 0 T := by
  have hi : IntervalIntegrable u volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hr := Measure.restrict_mono_set (μ := volume) (Ioc_subset_Icc_self (a := 0) (b := T))
    exact IntegrableOn.of_bound
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
      (hu.mono_measure hr).aestronglyMeasurable A
      ((hb.filter_mono (ae_mono hr)).mono fun _ h => by rwa [Real.norm_eq_abs])
  have hd : ContinuousOn (drift ∘ f) (uIcc 0 T) := by
    rw [uIcc_of_le ht]
    exact (continuous_iff_continuousAt.mpr fun q =>
      (drift_analytic q).continuousAt).comp_continuousOn hc
  have he : (fun r => rhs (u r) (f r)) = fun r => (drift ∘ f) r + u r • g 0 := by
    funext r
    simp [rhs,drift,g]
  rw [he]
  exact hd.intervalIntegrable.add (hi.smul_continuousOn continuousOn_const)

def Solves (T : ℝ) (u : ℝ → ℝ) (f : ℝ → Four) : Prop :=
  f 0 = 0 ∧ AbsolutelyContinuousOnInterval f 0 T ∧
  ∀ᵐ r ∂volume.restrict (Icc 0 T), HasDerivAt f (rhs (u r) (f r)) r

theorem Input.solves (ht : 0 ≤ T) (h : Input A T u f) : Solves T u f := by
  have hi := rhs_integrable ht h.meas h.bound h.cont
  let p := fun t => ∫ r in (0:ℝ)..t, rhs (u r) (f r)
  have he : EqOn p f (Icc 0 T) := by
    intro t hh
    rw [show p t = _ from (h.integral 0 t le_rfl hh.1 hh.2).symm,h.start,sub_zero]
  refine ⟨h.start,(primitive_ac ht hi).congr (by rwa [uIcc_of_le ht]),?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have h₀ : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff,measure_singleton]
  have hT : ∀ᵐ x : ℝ, x ≠ T := by simp [ae_iff,measure_singleton]
  filter_upwards [hi.ae_hasDerivAt_integral,h₀,hT] with x hx hx₀ hxT hx'
  rw [uIcc_of_le ht] at hx
  have hh := Icc_mem_nhds (lt_of_le_of_ne hx'.1 hx₀.symm) (lt_of_le_of_ne hx'.2 hxT)
  exact (hx hx' 0 (left_mem_Icc.mpr ht)).congr_of_eventuallyEq
    (eventually_of_mem hh fun _ hq => (he hq).symm)

end Switching.Access.Kawski
