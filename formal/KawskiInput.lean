module
public import MCSSStatementBase

public import KawskiControl
public import KawskiObstacle

@[expose] public section

/-! Pass from the integral formulation with an a.e. amplitude
bound to the scalar derivative conditions used for the sign obstruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

open MeasureTheory
variable {f : ℝ → Four} {p : ℝ → ℝ}

structure Input (A T : ℝ) (p : ℝ → ℝ) (f : ℝ → Four) : Prop where
  meas : AEMeasurable p (volume.restrict (Icc 0 T))
  bound : ∀ᵐ r ∂volume.restrict (Icc 0 T), |p r| ≤ A
  cont : ContinuousOn f (Icc 0 T)
  start : f 0 = 0
  integral : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    f b - f a = ∫ r in a..b, rhs (p r) (f r)

lemma Input.project (H : Input A T p f) (ha : a ∈ Icc 0 T) (L : Four →L[ℝ] ℝ) :
    L (f a) = ∫ r in (0:ℝ)..a, L (rhs (p r) (f r)) := by
  have hi : IntervalIntegrable p volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1]
    have hr := Measure.restrict_mono_set (μ := volume)
      ((Ioc_subset_Icc_self (a := 0)).trans (Icc_subset_Icc le_rfl ha.2))
    exact IntegrableOn.of_bound
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
      (H.meas.mono_measure hr).aestronglyMeasurable A
      ((H.bound.filter_mono (ae_mono hr)).mono fun _ h => by rwa [Real.norm_eq_abs])
  have hc : ContinuousOn (drift ∘ f) (uIcc 0 a) := by
    rw [uIcc_of_le ha.1]
    exact (continuous_iff_continuousAt.mpr fun q =>
      (drift_analytic q).continuousAt).comp_continuousOn (H.cont.mono (Icc_subset_Icc le_rfl ha.2))
  have he : (fun r => rhs (p r) (f r)) = fun r => (drift ∘ f) r + p r • g 0 := by
    funext r
    simp [rhs,drift,g]
  have hv : IntervalIntegrable (fun r => rhs (p r) (f r)) volume 0 a := by
    rw [he]
    exact (hc.intervalIntegrable).add (hi.smul_continuousOn continuousOn_const)
  rw [L.intervalIntegral_comp_comm hv,← H.integral 0 a le_rfl ha.1 ha.2,H.start,sub_zero]

lemma Input.component (H : Input A T p f) (ha : a ∈ Ioo 0 T)
    (L : Four →L[ℝ] ℝ) (g : ℝ → ℝ) (hc : ContinuousOn g (Icc 0 T))
    (he : ∀ r, L (rhs (p r) (f r)) = g r) :
    HasDerivAt (fun r => L (f r)) (g a) a := by
  have hh : IntervalIntegrable g volume 0 a := ContinuousOn.intervalIntegrable
    (by rw [uIcc_of_le ha.1.le]; exact hc.mono (Icc_subset_Icc le_rfl ha.2.le))
  have hr := Icc_mem_nhds ha.1 ha.2
  have hm := (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo a ha
  apply (intervalIntegral.integral_hasDerivAt_right hh hm (hc.continuousAt hr)).congr_of_eventuallyEq
  filter_upwards [hr] with t ht
  exact (H.project ht L).trans (intervalIntegral.integral_congr fun r _ => he r)

theorem Input.curve (H : Input A T p f) (hA : 0 ≤ A) (ht : 0 ≤ T) :
    Curve A T (fun t => (f t).1) (fun t => (f t).2.1)
      (fun t => (f t).2.2.1) (fun t => (f t).2.2.2) := by
  let Q := ContinuousLinearMap.snd ℝ ℝ State
  have hc := H.cont
  refine ⟨ht,by simp [H.start],by simp [H.start],?_,hc.snd.fst,hc.snd.snd.fst,hc.snd.snd.snd,
    fun t h => H.component h (px.comp Q) _ hc.fst (fun _ => rfl),
    fun t h => H.component h (py.comp Q) _ (hc.fst.pow 3) (fun _ => rfl),
    fun t h => H.component h (pz.comp Q) _ ((hc.snd.snd.fst.pow 2).sub
      (hc.snd.fst.pow 7)) (fun _ => rfl)⟩
  intro t h
  have hp : (f t).1 = ∫ r in (0:ℝ)..t, p r := H.project h (ContinuousLinearMap.fst ℝ ℝ State)
  have hb : ∀ᵐ r ∂volume, r ∈ uIoc 0 t → ‖p r‖ ≤ A := by
    rw [uIoc_of_le h.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp H.bound] with r hr hh
    rw [Real.norm_eq_abs]
    exact hr ⟨hh.1.le,hh.2.trans h.2⟩
  rw [hp,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae hb).trans
  rw [sub_zero,abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left h.2 hA

theorem sign_obstruction (hA : 0 < A) (n : ℕ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ p f, Input A T p f →
      AtMost (fun t => (f t).1) 0 T n → 0 ≤ (f T).2.2.2 := by
  filter_upwards [Low.pos_right,Two.small_lt zero_lt_one,Two.small_mul A zero_lt_one,
    Two.small_mul ((4*(n+2:ℝ))^6) zero_lt_one] with T ht hT ha hn p f hf hs
  exact (hf.curve hA.le ht.le).obstacle hT.le ha.le (by rw [mul_comm]; exact hn.le) hs

end Switching.Access.Kawski
