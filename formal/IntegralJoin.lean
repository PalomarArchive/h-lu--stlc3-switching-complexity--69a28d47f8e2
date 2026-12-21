module
public import MCSSStatementBase

public import PaperSchedules

@[expose] public section

/-! Gluing equal controls preserves integrals on the full closed arc.
The classical-solution part follows Leg.join in SharpJoin. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric MeasureTheory
open scoped Topology
variable {F G : Pair} {C : Alphabet} {i : Kind} {k : ℕ}
  {a b c a' b' : State} {u v t L : ℝ}

theorem Leg.integral_join (v : Leg F u a b) (w : Leg F u b c) (hb : ContinuousAt (act F u) b) :
    ∃ z : Leg F u a c, z.h = v.h+w.h ∧
      (∀ P, z.On P ↔ v.On P ∧ w.On P) ∧
      ∀ f : State → ℝ, Continuous f → z.integral f = v.integral f + w.integral f := by
  let g := fun t => if t ≤ v.h then v.g t else w.g (t-v.h)
  have h₁ := v.pos
  have h₂ : v.h < v.h+w.h := lt_add_of_pos_right _ w.pos
  have hL (t : ℝ) (ht : t ≤ v.h) : g t = v.g t := ite_eq_left ht
  have hR (t : ℝ) (ht : v.h ≤ t) : g t = w.g (t-v.h) := by
    rcases ht.eq_or_lt with h|h
    · rw [← h,hL _ le_rfl,v.finish,sub_self,w.start]
    · exact ite_eq_right h.not_ge
  have hc : ContinuousOn g (Icc 0 (v.h+w.h)) := by
    rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le]
    apply ContinuousOn.union_of_isClosed (v.cont.congr (fun t ht => hL t ht.2)) _
      isClosed_Icc isClosed_Icc
    apply ContinuousOn.congr (w.cont.comp' (f := fun t => t-v.h) (by fun_prop)
      (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    exact fun t ht => hR t ht.1
  have hl (t : ℝ) (ht : t ∈ Ioo 0 v.h) : HasDerivAt g (act F u (g t)) t := by
    rw [hL t ht.2.le]
    exact (v.ode _ ht).congr_of_eventuallyEq ((eventually_lt_nhds ht.2).mono
      (fun _ h => hL _ h.le))
  have hr (t : ℝ) (ht : t ∈ Ioo v.h (v.h+w.h)) : HasDerivAt g (act F u (g t)) t := by
    rw [hR t ht.1.le]
    have h := w.ode (t-v.h) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (h.comp_sub_const t v.h).congr_of_eventuallyEq ((eventually_gt_nhds ht.1).mono
      (fun _ h => hR _ h.le))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (v.h+w.h)) : HasDerivAt g (act F u (g t)) t := by
    rcases lt_trichotomy t v.h with h|h|h
    · exact hl t ⟨ht.1,h⟩
    · subst t
      exact join_deriv h₁ h₂ hc (by rw [hL _ le_rfl,v.finish]; exact hb) hl hr
    · exact hr t ⟨h,ht.2⟩
  refine ⟨⟨_,h₁.trans h₂,g,by rw [hL _ h₁.le,v.start],
    by rw [hR _ h₂.le,add_sub_cancel_left,w.finish],hc,hd⟩,rfl,?_,?_⟩
  · intro P
    change (∀ t ∈ Icc 0 (v.h+w.h), P (g t)) ↔ _
    constructor
    · intro hp
      constructor
      · intro t ht
        rw [← hL t ht.2]
        exact hp t ⟨ht.1,ht.2.trans h₂.le⟩
      intro t ht
      have h := hp (v.h+t) ⟨add_nonneg h₁.le ht.1,add_le_add_right ht.2 _⟩
      rwa [hR _ (le_add_of_nonneg_right ht.1),add_sub_cancel_left] at h
    rintro ⟨hv,hw⟩ t ht
    rcases le_total t v.h with h|h
    · rw [hL t h]
      exact hv _ ⟨ht.1,h⟩
    rw [hR t h]
    exact hw _ ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩
  intro f hf
  have hg := hf.comp_continuousOn hc
  have ha : IntervalIntegrable (fun t => f (g t)) volume 0 v.h :=
    (hg.mono (Icc_subset_Icc le_rfl h₂.le)).intervalIntegrable_of_Icc h₁.le
  have hb : IntervalIntegrable (fun t => f (g t)) volume v.h (v.h+w.h) :=
    (hg.mono (Icc_subset_Icc h₁.le le_rfl)).intervalIntegrable_of_Icc h₂.le
  have ha' : (∫ t in (0:ℝ)..v.h, f (g t)) = v.integral f := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₁.le]
    intro s hs
    exact congrArg f (hL _ hs.2)
  have hb' : (∫ t in v.h..v.h+w.h, f (g t)) = w.integral f := by
    rw [show w.integral f = ∫ t in v.h..v.h+w.h, f (w.g (t-v.h)) by
      rw [intervalIntegral.integral_comp_sub_right (fun t => f (w.g t)),sub_self,
        add_sub_cancel_left]; rfl]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₂.le]
    intro s hs
    exact congrArg f (hR _ hs.1)
  exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm.trans (congrArg₂ (·+·) ha' hb')

end Switching.Two
