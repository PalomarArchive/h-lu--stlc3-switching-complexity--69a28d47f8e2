module
public import MCSSStatementBase

public import KawskiIntegral

@[expose] public section

/-! The pointwise bounded control convention with absolutely continuous solutions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric MeasureTheory
open scoped Topology
variable {A T : ℝ} {f : ℝ → Four} {u : ℝ → ℝ}

theorem Solves.input (ht : 0 ≤ T) (h : Solves T u f)
    (hu : AEMeasurable u (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ r ∂volume.restrict (Icc 0 T), |u r| ≤ A) : Input A T u f := by
  obtain ⟨h₀,hf,hd⟩ := h
  have hc := hf.continuousOn
  rw [uIcc_of_le ht] at hc
  have hi := rhs_integrable ht hu hb hc
  let v := fun t => rhs (u t) (f t)
  let p := fun t => ∫ r in (0:ℝ)..t, v r
  have hz : ∀ᵐ t : ℝ, t ∈ uIcc (0:ℝ) T → HasDerivAt (f-p) 0 t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd,hi.ae_hasDerivAt_integral]
      with t h₁ h₂ h'
    have hh := (h₁ (by rwa [uIcc_of_le ht] at h')).sub (h₂ h' 0 (by simp))
    rwa [sub_self] at hh
  obtain ⟨C,hC⟩ := (hf.sub (primitive_ac ht hi)).const_of_ae_hasDerivAt_zero hz
  have he (t : ℝ) (ht' : t ∈ Icc 0 T) : f t - p t = C := hC _ (by rwa [uIcc_of_le ht])
  have hv (t : ℝ) (ht' : t ∈ Icc 0 T) : IntervalIntegrable v volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht'.1,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl ht'.2)
  refine ⟨hu,hb,hc,h₀,?_⟩
  intro a b ha hab hb'
  have hm : a ∈ Icc 0 T := ⟨ha,hab.trans hb'⟩
  have hn : b ∈ Icc 0 T := ⟨ha.trans hab,hb'⟩
  calc
    f b - f a = (f b - p b) - (f a - p a) + (p b - p a) := by abel
    _ = p b - p a := by rw [he b hn,he a hm,sub_self,zero_add]
    _ = _ := intervalIntegral.integral_interval_sub_left (hv _ hn) (hv _ hm)

def odeEnds (A T : ℝ) : Set Four :=
  {q | ∃ (u : ℝ → ℝ) (f : ℝ → Four),
    Measurable u ∧ (∀ r, |u r| ≤ A) ∧ Solves T u f ∧ f T = q}

theorem ode_eq (ha : 0 ≤ A) (ht : 0 ≤ T) : odeEnds A T = D A T := by
  ext q
  constructor
  · rintro ⟨u,f,hm,hb,hf,hq⟩
    have h := hf.input ht hm.aemeasurable (Eventually.of_forall hb)
    exact ⟨u,f,h.meas,h.bound,h.cont,h.start,hq,h.integral⟩
  rw [← bounded_eq ha]
  rintro ⟨u,f,hm,hb,hc,h₀,hq,hi⟩
  have h : Input A T u f := ⟨hm.aemeasurable,Eventually.of_forall hb,hc,h₀,hi⟩
  exact ⟨u,f,hm,hb,h.solves ht,hq⟩

theorem prescribed_ode (ha : 0 < A) (ht : 0 < T) : (0:Four) ∈ interior (odeEnds A T) := by
  rw [ode_eq ha.le ht.le]
  exact prescribed_time ha ht

end Switching.Access.Kawski
