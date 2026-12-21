module
public import MCSSStatementBase

public import MeanTransfer

@[expose] public section

/-! Embedding finite words into the measurable formulation.
The value assigned to the control at a switch is immaterial. -/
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
variable {u v : ℝ → ℝ}

structure Driven (V : Fields Bool E) (S : ℝ) (u : ℝ → ℝ) (x : ℝ → E) : Prop where
  run : Run V x S
  meas : Measurable u
  range : ∀ t, u t ∈ Icc (0:ℝ) 1
  integral : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S →
    x b - x a = ∫ t in a..b, velocity V u x t

theorem vel_integrable (hv : ∀ i, Continuous (V i)) (hab : a ≤ b)
    (hm : Measurable u) (hu : ∀ t, u t ∈ Icc (0:ℝ) 1)
    (hx : ContinuousOn x (Icc a b)) :
    IntervalIntegrable (velocity V u x) volume a b := by
  have h₁ := unit_integrable hab hm.aemeasurable (Eventually.of_forall hu)
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  have him : ContinuousOn x (uIcc a b) := by rwa [uIcc_of_le hab]
  exact ((hc.sub h₁).smul_continuousOn ((hv false).comp_continuousOn him)).add
    (h₁.smul_continuousOn ((hv true).comp_continuousOn him))

theorem Driven.join (hv : ∀ i, Continuous (V i))
    (hx : Driven V S u x) (hy : Driven V T v y) (he : x S = y 0) :
    Driven V (S+T) (paste u v S) (paste x y S) := by
  have hr := hx.run.paste hy.run he
  have hm : Measurable (paste u v S) := Measurable.ite measurableSet_Iic hx.meas
    (hy.meas.comp (measurable_id.sub measurable_const))
  have hu (r) : paste u v S r ∈ Icc (0:ℝ) 1 := by
    by_cases h : r ≤ S
    · rw [paste_left _ _ h]; exact hx.range _
    simpa only [paste,ite_eq_right h] using hy.range (r-S)
  let f := velocity V (paste u v S) (paste x y S)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S+T) :
      IntervalIntegrable f volume a b :=
    vel_integrable hv hab hm hu (hr.cont.mono (Icc_subset_Icc ha hb))
  have hl (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
      paste x y S b - paste x y S a = ∫ r in a..b, f r := by
    rw [paste_left _ _ hb,paste_left _ _ (hab.trans hb),hx.integral _ _ ha hab hb]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro r h
    simp only [f,velocity,paste_left _ _ (h.2.le.trans hb)]
  have hd (a b : ℝ) (ha : S ≤ a) (hab : a ≤ b) (hb : b ≤ S+T) :
      paste x y S b - paste x y S a = ∫ r in a..b, f r := by
    rw [paste_right he (ha.trans hab),paste_right he ha,hy.integral _ _
      (sub_nonneg.mpr ha) (by linarith) (by linarith),
      ← intervalIntegral.integral_comp_sub_right]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro r h
    have hh := ha.trans_lt h.1
    simp only [f,velocity,paste,ite_eq_right hh.not_ge]
  refine ⟨hr,hm,hu,?_⟩
  intro a b ha hab hb
  rcases le_total b S with h|h
  · exact hl a b ha hab h
  rcases le_total S a with h'|h'
  · exact hd a b h' hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi a S ha h' (h.trans hb)) (hi S b hx.run.nonneg h hb),
    ← hl a S ha h' le_rfl,← hd S b le_rfl h hb]
  abel

variable [CompleteSpace E]

theorem arc_driven (hv : ∀ i, Continuous (V i)) (j : Physical.Weight)
    (l : Low.Arc (mix V j) p q) : Driven V l.h (fun _ => j.val) l.g := by
  refine ⟨arc_run V j l,measurable_const,fun _ => j.property,?_⟩
  intro a b ha hab hb
  have hc := l.cont.mono (Icc_subset_Icc ha hb)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc ?_
    (vel_integrable hv hab measurable_const (fun _ => j.property) hc)).symm
  exact fun t ht => l.deriv ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩

theorem trip_driven (hv : ∀ i, Continuous (V i)) (l : Trip (mix V) p q) :
    ∃ u x, Driven V l.time u x ∧ x 0 = p ∧ x l.time = q := by
  induction l with
  | nil a =>
    refine ⟨fun _ => 0,fun _ => a,⟨⟨le_rfl,continuousOn_const,?_⟩,measurable_const,
      fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩,rfl,rfl⟩
    · intro s t hs hst ht
      change t ≤ 0 at ht
      rw [show s = t by linarith]
      exact Cell.zero _ _ _
    intro s t hs hst ht
    change t ≤ 0 at ht
    simp [show s = t by linarith]
  | cons j l w ih =>
    obtain ⟨u,x,hx,h₀,hq⟩ := ih
    have he := l.finish.trans h₀.symm
    exact ⟨_,_,(arc_driven hv j l).join hv hx he,
      (paste_left _ _ l.pos.le).trans l.start,
      (paste_right he (le_add_of_nonneg_right w.nonneg)).trans
        (by rw [add_sub_cancel_left,hq])⟩

theorem pc_measurable (hv : ∀ i, Continuous (V i)) :
    exactTime (mix V) S ⊆ measurableEnds V S := by
  rintro q ⟨w,_,rfl⟩
  obtain ⟨u,x,h,h₀,hq⟩ := trip_driven hv w
  exact ⟨u,x,h.meas.aemeasurable,Eventually.of_forall h.range,h.run.cont,h₀,hq,h.integral⟩

end Switching.Relax
