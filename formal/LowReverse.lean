module
public import MCSSStatementBase

public import LowThreshold

@[expose] public section

/-! Reversing every piece for the negated fields preserves the exact
word length, total duration and number of changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ} {N k : ℕ}
  {w w' : List (ι × ℝ)}

theorem Segment.reverse (s : Segment f h a b) : Segment (-f) h b a := by
  obtain ⟨hp,g,hg,hb,hd⟩ := s
  refine ⟨hp,fun t => g (h-t),by simpa using hb,by simpa using hg,?_⟩
  have hm : MapsTo (fun t => h-t) (Icc 0 h) (Icc 0 h) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  intro u hu
  simpa only [neg_smul,one_smul,Function.comp_def,Pi.neg_apply] using
    (hd _ (hm hu)).scomp u ((hasDerivAt_id' u).const_sub h).hasDerivWithinAt hm

theorem Path.reverse (h : Path V w a b) : Path (-V) w.reverse b a := by
  induction w generalizing a with
  | nil => exact (show a = b from h).symm
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    obtain ⟨x,h₁,h₂⟩ := h
    rw [List.reverse_cons]
    exact (ih h₂).append ⟨a,h₁.reverse,rfl⟩

theorem reverse_path : Path (-V) w.reverse b a ↔ Path V w a b :=
  ⟨fun h => by simpa using h.reverse,Path.reverse⟩

theorem reverse_duration (l : List (ι × ℝ)) :
    Physical.duration l.reverse = Physical.duration l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    simp only [List.reverse_cons,Physical.duration_append,Physical.duration,ih,add_zero,add_comm]

theorem Trip.reverse (v : Trip V a b) :
    ∃ u : Trip (-V) b a, u.len = v.len ∧ u.time = v.time := by
  obtain ⟨w,hw,hl,ht⟩ := v.list
  obtain ⟨u,hu,he⟩ := hw.reverse.trip
  exact ⟨u,hu.trans (List.length_reverse.trans hl),
    he.trans ((reverse_duration _).trans ht)⟩

variable [DecidableEq ι]

lemma changes_last (l : List (ι × ℝ)) (p q : ι × ℝ) :
    Physical.changes (l ++ [p,q]) = Physical.changes (l ++ [p]) +
      (if q.1 = p.1 then 0 else 1) := by
  induction l with
  | nil =>
    obtain ⟨i,t⟩ := p
    obtain ⟨j,s⟩ := q
    simp [Physical.changes,eq_comm]
  | cons x l ih =>
    obtain ⟨i,t⟩ := x
    cases l with
    | nil =>
      obtain ⟨j,s⟩ := p
      simp only [List.nil_append,List.cons_append] at ih ⊢
      conv_lhs => rw [Physical.changes]
      conv_rhs => lhs; rw [Physical.changes]
      rw [ih,add_assoc]
    | cons y l =>
      obtain ⟨j,s⟩ := y
      simp only [List.cons_append] at ih ⊢
      conv_lhs => rw [Physical.changes]
      conv_rhs => lhs; rw [Physical.changes]
      rw [ih,add_assoc]

theorem reverse_changes (l : List (ι × ℝ)) :
    Physical.changes l.reverse = Physical.changes l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    cases l with
    | nil => rfl
    | cons p l =>
      obtain ⟨j,s⟩ := p
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,changes_last]
      rw [List.reverse_cons] at ih
      rw [ih]
      conv_rhs => rw [Physical.changes]
      exact add_comm _ _

end Switching.Low
