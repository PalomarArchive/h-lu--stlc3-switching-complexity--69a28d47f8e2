import LowLists

/-! Merging equal neighbors, subdivision into exactly N+1 pieces, and identification with the previous three-dimensional semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ} {N k : ℕ}
  {w : List (ι × ℝ)}

lemma Path.extend (hw : Path V w a b) (hn : w ≠ []) (hl : w.length ≤ k) :
    ∃ v, Path V v a b ∧ v.length = k ∧ Physical.duration v = Physical.duration w := by
  induction k, hl using Nat.le_induction with
  | base => exact ⟨w,hw,rfl,rfl⟩
  | succ k hk ih =>
    obtain ⟨v,hv,hl',ht⟩ := ih
    cases v with
    | nil => simp at hl'; have := List.length_pos_iff.mpr hn; omega
    | cons p v =>
      obtain ⟨j,t⟩ := p
      obtain ⟨x,hs,hx⟩ := hv
      obtain ⟨c,hc,hd⟩ := hs.split (half_pos hs.1) (half_lt_self hs.1)
      refine ⟨(j,t/2)::(j,t-t/2)::v,⟨c,hc,x,hd,hx⟩,?_,?_⟩
      · simpa only [List.length_cons] using congrArg (·+1) hl'
      · simp only [Physical.duration] at ht ⊢
        linarith only [ht]

theorem exact_pieces :
    reachable V T (N+1) =
      {b | ∃ w, w.length = N+1 ∧ Physical.duration w < T ∧ Path V w 0 b} := by
  rw [list_iff]
  ext b
  constructor
  · rintro ⟨w,hn,hl,ht,hw⟩
    obtain ⟨v,hv,he,hv'⟩ := hw.extend hn hl
    exact ⟨v,he,hv'.trans_lt ht,hv⟩
  rintro ⟨v,hl,ht,hv⟩
  exact ⟨v,List.length_pos_iff.mp (by omega),hl.le,ht,hv⟩

theorem physical_path {V : Fields ι State} {x y : State} :
    Path V w x y ↔ Physical.Path V w x y := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨l,s⟩ := p
    simp only [Path,Physical.Path,Segment,Physical.Segment,ih]

theorem physical_pieces {V : Fields ι State} :
    reachable V T (N+1) = Physical.segments V T N := by
  rw [list_iff]
  simp only [Physical.segments,physical_path]

theorem physical_all {V : Fields ι State} : all V T = Physical.all V T := by
  rw [all_iff]
  simp only [Physical.all,physical_pieces]

theorem physical_stlc {V : Fields ι State} : STLC V ↔ Physical.controllable V := by
  simp only [STLC,Physical.controllable,physical_all]

variable [DecidableEq ι]

def reach (V : Fields ι E) (T : ℝ) (N : ℕ) : Set E :=
  {q | ∃ w, w ≠ [] ∧ Physical.changes w ≤ N ∧ Physical.duration w < T ∧ Path V w 0 q}

lemma compact_nonempty (hw : Path V ((i,h)::w) a b) :
    ∃ t v, Path V ((i,t)::v) a b ∧ Physical.duration ((i,t)::v) = Physical.duration ((i,h)::w) ∧
      ((i,t)::v).length = Physical.changes ((i,h)::w)+1 := by
  induction w generalizing a h i with
  | nil => exact ⟨h,[],hw,rfl,by simp [Physical.changes]⟩
  | cons p w ih =>
    obtain ⟨j,s⟩ := p
    obtain ⟨x,h₁,h₂⟩ := hw
    obtain ⟨t,v,⟨y,h₃,h₄⟩,ht,hl⟩ := ih h₂
    by_cases he : i=j
    · subst j
      refine ⟨h+t,v,⟨y,h₁.join h₃,h₄⟩,?_,?_⟩
      · simp only [Physical.duration] at ht ⊢
        linarith only [ht]
      · rw [Physical.changes,ite_eq_left rfl,zero_add]; exact hl
    refine ⟨h,(j,t)::v,⟨x,h₁,y,h₃,h₄⟩,?_,?_⟩
    · simp only [Physical.duration] at ht ⊢
      linarith only [ht]
    · rw [Physical.changes,ite_eq_right he,List.length_cons,hl]; omega

theorem reach_eq : reach V T N = reachable V T (N+1) := by
  rw [list_iff]
  ext q
  constructor
  · rintro ⟨w,hne,hn,ht,hw⟩
    cases w with
    | nil => contradiction
    | cons p w =>
      obtain ⟨j,t⟩ := p
      obtain ⟨s,v,hp,he,hl⟩ := compact_nonempty hw
      exact ⟨_,List.cons_ne_nil _ _,hl.le.trans (Nat.succ_le_succ hn),he.trans_lt ht,hp⟩
  rintro ⟨w,hne,hn,ht,hw⟩
  exact ⟨w,hne,Nat.le_of_succ_le_succ ((Physical.changes_le _ hne).trans hn),ht,hw⟩

theorem all_reach : all V T = ⋃ N, reach V T N := by simp only [reach_eq,← all_iff]

theorem physical_reach {V : Fields ι State} : reach V T N = Physical.reach V T N := by
  simp only [reach,Physical.reach,physical_path]

end Switching.Low

