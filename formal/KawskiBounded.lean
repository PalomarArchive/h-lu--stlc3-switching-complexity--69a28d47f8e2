module
public import MCSSStatementBase

public import KawskiComparison

@[expose] public section

/-! Measurable controls with a pointwise amplitude bound give the same endpoints.
Changing the control on a null set preserves the entire continuous trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric MeasureTheory
open scoped Topology
variable {A T : ℝ} {f : ℝ → Four} {u : ℝ → ℝ}

def boundedEnds (A T : ℝ) : Set Four := {q | ∃ (p : ℝ → ℝ) (x : ℝ → Four),
  Measurable p ∧ (∀ t, |p t| ≤ A) ∧
  ContinuousOn x (Icc 0 T) ∧ x 0 = 0 ∧ x T = q ∧
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    x b - x a = ∫ r in a..b, rhs (p r) (x r)}

theorem Input.representative (ha : 0 ≤ A) (h : Input A T u f) :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ t, |p t| ≤ A) ∧
      (u =ᵐ[volume.restrict (Icc 0 T)] p) ∧ Input A T p f := by
  let p := fun t => max (-A) (min A (h.meas.mk u t))
  have hm : Measurable p :=
    measurable_const.max (measurable_const.min h.meas.measurable_mk)
  have hb (t) : |p t| ≤ A :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have he : u =ᵐ[volume.restrict (Icc 0 T)] p := by
    filter_upwards [h.meas.ae_eq_mk,h.bound] with t ht ht'
    unfold p
    rw [← ht,min_eq_right (abs_le.mp ht').2,max_eq_right (abs_le.mp ht').1]
  refine ⟨p,hm,hb,he,hm.aemeasurable,Eventually.of_forall hb,h.cont,h.start,?_⟩
  intro a b ha' hab hb'
  rw [h.integral a b ha' hab hb']
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he] with r hr
  intro h'
  rw [hr ⟨ha'.trans h'.1.le,h'.2.trans hb'⟩]

theorem bounded_eq (ha : 0 ≤ A) (T : ℝ) : boundedEnds A T = D A T := by
  ext q
  constructor
  · rintro ⟨u,f,hm,hb,hc,h₀,ht,hi⟩
    exact ⟨u,f,hm.aemeasurable,Eventually.of_forall hb,hc,h₀,ht,hi⟩
  rintro ⟨u,f,hm,hb,hc,h₀,ht,hi⟩
  obtain ⟨p,hp,hb',_,h⟩ := Input.representative (f := f) (u := u) (T := T) ha ⟨hm,hb,hc,h₀,hi⟩
  exact ⟨p,f,hp,hb',hc,h₀,ht,h.integral⟩

theorem prescribed_bounded (ha : 0 < A) (ht : 0 < T) :
    (0:Four) ∈ interior (boundedEnds A T) := by
  rw [bounded_eq ha.le]
  exact prescribed_time ha ht

end Switching.Access.Kawski
