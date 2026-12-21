module
public import MCSSStatementBase

public import PhysicalSegment

@[expose] public section

/-! Finite lists of physical controls and positive durations. The
two budget conventions below count cuts and actual control changes.
Merging adjacent identical controls preserves both endpoints and time. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}




















theorem Path.positive (hw : Path V w a b) : ∀ p ∈ w, 0 < p.2 := by
  induction w generalizing a with
  | nil => simp
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨c,h₁,h₂⟩ := hw
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact h₁.1
    · exact ih h₂ _ h

theorem Path.unique (hv : ∀ j, ContDiff ℝ 1 (V j))
    (hw : Path V w a b) (hw' : Path V w a c) : b = c := by
  induction w generalizing a with
  | nil => exact Eq.trans (Eq.symm hw) hw'
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨d,h₁,h₂⟩ := hw
    obtain ⟨d',h₃,h₄⟩ := hw'
    obtain rfl := h₁.unique (hv _) h₃
    exact ih h₂ h₄

theorem Path.append (hw : Path V w a b) (hw' : Path V w' b c) :
    Path V (w++w') a c := by
  induction w generalizing a with
  | nil => simpa only [List.nil_append,show a = b from hw] using hw'
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨d,h₁,h₂⟩ := hw
    exact ⟨d,h₁,ih h₂⟩

theorem duration_append (w w' : List (ι × ℝ)) :
    duration (w++w') = duration w+duration w' := by
  induction w with
  | nil => simp [duration]
  | cons p w ih => obtain ⟨j,t⟩ := p; simp [duration,ih,add_assoc]

variable [DecidableEq ι]









theorem changes_le (w : List (ι × ℝ)) (hne : w ≠ []) :
    changes w+1 ≤ w.length := by
  induction w with
  | nil => contradiction
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    cases w with
    | nil => simp [changes]
    | cons p w =>
      obtain ⟨k,s⟩ := p
      specialize ih (List.cons_ne_nil _ _)
      rw [changes,List.length_cons]
      split <;> omega

theorem compact_nonempty (hv : ∀ j, Continuous (V j))
    (hw : Path V ((j,h)::w) a b) :
    ∃ t w', Path V ((j,t)::w') a b ∧ duration ((j,t)::w') = duration ((j,h)::w) ∧
      ((j,t)::w').length = changes ((j,h)::w)+1 := by
  induction w generalizing a h j with
  | nil => exact ⟨h,[],hw,rfl,by simp [changes]⟩
  | cons p w ih =>
    obtain ⟨k,s⟩ := p
    obtain ⟨c,h₁,h₂⟩ := hw
    obtain ⟨t,w',⟨d,h₃,h₄⟩,ht,hl⟩ := ih h₂
    by_cases he : j=k
    · subst k
      refine ⟨h+t,w',⟨d,h₁.join (hv _) h₃,h₄⟩,?_,?_⟩
      · simp only [duration] at ht ⊢; linarith only [ht]
      · rw [changes,ite_eq_left rfl,zero_add]; exact hl
    · refine ⟨h,(k,t)::w',⟨c,h₁,d,h₃,h₄⟩,?_,?_⟩
      · simp only [duration] at ht ⊢; linarith only [ht]
      · rw [changes,ite_eq_right he,List.length_cons,hl]; omega

theorem reach_eq (hv : ∀ j, Continuous (V j)) (T : ℝ) (N : ℕ) :
    reach V T N = segments V T N := by
  ext q
  constructor
  · rintro ⟨w,hne,hn,ht,hw⟩
    cases w with
    | nil => contradiction
    | cons p w =>
      obtain ⟨j,t⟩ := p
      obtain ⟨d,w',hp,he,hl⟩ := compact_nonempty hv hw
      exact ⟨_,List.cons_ne_nil _ _,hl.le.trans (Nat.succ_le_succ hn),he.trans_lt ht,hp⟩
  · rintro ⟨w,hne,hn,ht,hw⟩
    exact ⟨w,hne,Nat.le_of_succ_le_succ ((changes_le _ hne).trans hn),ht,hw⟩

end Switching.Physical
