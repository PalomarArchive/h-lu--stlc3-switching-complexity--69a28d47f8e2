module
public import MCSSStatementBase

public import SharpMass
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

/-! Equal neighboring arcs really do glue to a single classical solution.
This is used both for sharp obstruction and for counting constructive words. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def Regular (F : Pair) (q : State) : Prop := ∀ u : ℝ, ContinuousAt (act F u) q

theorem Shape.regular (J : Shape F k) : ∀ᶠ q in 𝓝 (0:State), Regular F q := by
  filter_upwards [(J.smooth false).eventually (by simp),(J.smooth true).eventually (by simp)]
    with q h₁ h₂ u
  exact ((continuousAt_const (y := 1-wt u)).smul h₁.continuousAt).add
    ((continuousAt_const (y := wt u)).smul h₂.continuousAt)

theorem Shape.smooth_trip (J : Shape F k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet} {a : State} (w : Trip F C 0 a),
      (∀ {u}, C u → PC u) → w.time ≤ δ → w.On (Regular F) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp J.regular
  obtain ⟨δ,hδ,hs⟩ := short_stays (fun i => (J.smooth i).continuousAt) hr
  exact ⟨δ,hδ,fun w hc hw => (hs hc w (by simpa using hδ.le) hw).imp
    (fun _ h => hb (mem_closedBall_zero_iff.mpr h))⟩

theorem join_deriv {g : ℝ → State} {f : State → State} (h₁ : 0 < x) (h₂ : x < y)
    (hc : ContinuousOn g (Icc 0 y)) (hf : ContinuousAt f (g x))
    (hl : ∀ t ∈ Ioo 0 x, HasDerivAt g (f (g t)) t)
    (hr : ∀ t ∈ Ioo x y, HasDerivAt g (f (g t)) t) : HasDerivAt g (f (g x)) x := by
  have hg := hc.continuousAt (Icc_mem_nhds h₁ h₂)
  have h := (hf.comp hg).tendsto
  have hd := hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 x)
    (fun t ht => (hl t ht).differentiableAt.differentiableWithinAt)
    hg.continuousWithinAt (Ioo_mem_nhdsLT h₁)
    ((h.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem (Ioo_mem_nhdsLT h₁)
      (fun t ht => (hl t ht).deriv.symm)))
  have he := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo x y)
    (fun t ht => (hr t ht).differentiableAt.differentiableWithinAt)
    hg.continuousWithinAt (Ioo_mem_nhdsGT h₂)
    ((h.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem (Ioo_mem_nhdsGT h₂)
      (fun t ht => (hr t ht).deriv.symm)))
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hd.union he

theorem Leg.join (v : Leg F u a b) (w : Leg F u b c) (hb : ContinuousAt (act F u) b) :
    ∃ z : Leg F u a c, z.h = v.h+w.h ∧ ∀ P : State → Prop, v.On P → w.On P → z.On P := by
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
    by rw [hR _ h₂.le,add_sub_cancel_left,w.finish],hc,hd⟩,rfl,?_⟩
  intro P hp hq t ht
  change t ∈ Icc 0 (v.h+w.h) at ht
  change P (g t)
  rcases le_total t v.h with h|h
  · rw [hL _ h]; exact hp _ ⟨ht.1,h⟩
  · rw [hR _ h]; exact hq _ ⟨by linarith,by linarith [ht.2]⟩

end Switching.Two
