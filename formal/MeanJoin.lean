module
public import MCSSStatementBase

public import MeanCell

@[expose] public section

/-! Pasting estimate on a cell which crosses a switch. No global
smoothness at a switching time is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

def paste (x y : ℝ → E) (S t : ℝ) := if t ≤ S then x t else y (t-S)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma paste_left (x y : ℝ → E) (ht : t ≤ S) : paste x y S t = x t := ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma paste_right (he : x S = y 0) (ht : S ≤ t) : paste x y S t = y (t-S) := by
  rcases ht.eq_or_lt with rfl|hh
  · rw [paste_left x y le_rfl,sub_self,he]
  exact ite_eq_right hh.not_ge

theorem Run.paste (hx : Run V x S) (hy : Run V y T) (he : x S = y 0) :
    Run V (Relax.paste x y S) (S+T) := by
  have hs := hx.nonneg
  have ht := hy.nonneg
  have hst : S ≤ S+T := le_add_of_nonneg_right ht
  have hright : ∀ a b, S ≤ a → a ≤ b → b ≤ S+T → Cell V (Relax.paste x y S) a b := by
    intro a b ha hab hb
    obtain ⟨u,v,hu,hv,he',hc⟩ := hy.cells (a-S) (b-S) (sub_nonneg.mpr ha)
      (by linarith) (by linarith)
    refine ⟨u,v,hu,hv,by linarith,?_⟩
    intro A B D hd
    rw [paste_right he (ha.trans hab),paste_right he ha]
    have hh := hc A B D (by
      intro c hh
      have hm : c+S ∈ Icc a b := ⟨by linarith [hh.1],by linarith [hh.2]⟩
      have h := hd _ hm
      rwa [paste_right he (ha.trans hm.1),add_sub_cancel_right] at h)
    rwa [sub_sub_sub_cancel_right] at hh
  have hleft : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → Cell V (Relax.paste x y S) a b := by
    intro a b ha hab hb
    obtain ⟨u,v,hu,hv,he',hc⟩ := hx.cells a b ha hab hb
    refine ⟨u,v,hu,hv,he',?_⟩
    intro A B D hd
    rw [paste_left x y hb,paste_left x y (hab.trans hb)]
    exact hc A B D fun c hh => by simpa only [paste_left x y (hh.2.trans hb)] using hd _ hh
  refine ⟨add_nonneg hs ht,?_,?_⟩
  · rw [← Icc_union_Icc_eq_Icc hs hst]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact hx.cont.congr (fun t h => paste_left x y h.2)
    · have hm : MapsTo (fun t => t-S) (Icc S (S+T)) (Icc 0 T) :=
        fun _ h => ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩
      exact (hy.cont.comp (continuous_id.sub continuous_const).continuousOn hm).congr
        fun _ h => paste_right he h.1
  intro a b ha hab hb
  rcases le_total b S with h|h
  · exact hleft _ _ ha hab h
  rcases le_total S a with h'|h'
  · exact hright _ _ h' hab hb
  exact (hleft _ _ ha h' le_rfl).join (hright _ _ le_rfl h hb) h' h

theorem trip_run (w : Trip (mix V) p q) :
    ∃ x, Run V x w.time ∧ x 0 = p ∧ x w.time = q := by
  induction w with
  | nil a =>
    refine ⟨fun _ => a,⟨le_rfl,continuousOn_const,?_⟩,rfl,rfl⟩
    intro s t hs hst ht
    change t ≤ 0 at ht
    rw [show s = t by linarith]
    exact Cell.zero _ _ _
  | cons j l w ih =>
    obtain ⟨x,hx,h₁,h₂⟩ := ih
    have he := l.finish.trans h₁.symm
    exact ⟨_,(arc_run V j l).paste hx he,
      (paste_left _ _ l.pos.le).trans l.start,
      (paste_right he (le_add_of_nonneg_right w.nonneg)).trans
        (by rw [add_sub_cancel_left,h₂])⟩

end Switching.Relax
