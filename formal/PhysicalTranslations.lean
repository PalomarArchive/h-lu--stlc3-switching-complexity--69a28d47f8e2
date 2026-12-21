module
public import MCSSStatementBase

public import PhysicalWords

@[expose] public section

/-! Grouping all occurrences of each constant vector field. The
construction preserves strict positivity of retained durations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

namespace Translations
variable (d : ι → State)

def fields (j : ι) (_ : State) := d j

def displacement : List (ι × ℝ) → State
  | [] => 0
  | (j,t)::w => t • d j + displacement w

def Positive (w : List (ι × ℝ)) := ∀ p ∈ w, 0 < p.2

theorem pos_cons : Positive ((j,h)::w) ↔ 0 < h ∧ Positive w := by simp [Positive]
theorem pos_append : Positive (w++w') ↔ Positive w ∧ Positive w' := by simp [Positive,or_imp,
  forall_and]

theorem sum_append (w w' : List (ι × ℝ)) :
    displacement d (w++w') = displacement d w + displacement d w' := by
  induction w with
  | nil => simp [displacement]
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    simp [displacement,ih,add_assoc]

theorem straight (j : ι) (a : State) (hh : 0 < h) : Segment (fields d j) h a (a+h • d j) := by
  refine ⟨hh,fun t => a+t • d j,by simp,rfl,?_⟩
  intro t _
  simpa only [one_smul,fields] using
    (((hasDerivAt_id' t).smul_const (d j)).const_add a).hasDerivWithinAt (s := Icc 0 h)

theorem segment : Segment (fields d j) h a b ↔ 0 < h ∧ b = a+h • d j := by
  constructor
  · intro hs
    exact ⟨hs.1,hs.unique contDiff_const (straight d j a hs.1)⟩
  · rintro ⟨hh,rfl⟩
    exact straight d j a hh

theorem path : Path (fields d) w a b ↔ Positive w ∧ b = a+displacement d w := by
  induction w generalizing a with
  | nil => simp [Path,Positive,displacement,eq_comm]
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    simp only [Path,segment,ih,displacement,pos_cons]
    constructor
    · rintro ⟨c,⟨ht,rfl⟩,hw,rfl⟩
      exact ⟨⟨ht,hw⟩,add_assoc _ _ _⟩
    · rintro ⟨⟨ht,hw⟩,rfl⟩
      exact ⟨_,⟨ht,rfl⟩,hw,(add_assoc _ _ _).symm⟩

theorem group (w : List (ι × ℝ)) (hp : Positive w) :
    ∃ v : List (ι × ℝ), Positive v ∧ (v.map Prod.fst).Nodup ∧
      duration v = duration w ∧ displacement d v = displacement d w ∧ (w ≠ [] → v ≠ []) := by
  induction w with
  | nil => exact ⟨[],hp,by simp,rfl,rfl,id⟩
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨ht,hp⟩ := pos_cons.mp hp
    obtain ⟨v,hv,hn,he,hd,_⟩ := ih hp
    by_cases h : j ∈ v.map Prod.fst
    · obtain ⟨⟨k,s⟩,hs,hk⟩ := List.mem_map.mp h
      change k=j at hk
      subst k
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hs
      obtain ⟨hl,hr⟩ := pos_append.mp hv
      obtain ⟨hs',hr⟩ := pos_cons.mp hr
      refine ⟨l++(j,t+s)::r,pos_append.mpr ⟨hl,pos_cons.mpr ⟨add_pos ht hs',hr⟩⟩,?_,?_,?_,?_⟩
      · simpa only [List.map_append,List.map_cons] using hn
      · simp only [duration_append,duration] at he ⊢; linarith only [he]
      · simp only [sum_append,displacement,add_smul] at hd ⊢
        rw [← hd]; abel
      · simp
    · exact ⟨(j,t)::v,pos_cons.mpr ⟨ht,hv⟩,by simp [h,hn],
        by rw [duration,he,duration],by rw [displacement,hd,displacement],
        fun _ => List.cons_ne_nil _ _⟩

theorem bounded [Fintype ι] (T : ℝ) :
    all (fields d) T = segments (fields d) T (Fintype.card ι-1) := by
  apply Subset.antisymm _ (subset_iUnion _ _)
  intro q h
  obtain ⟨N,w,hne,_,ht,hw⟩ := mem_iUnion.mp h
  obtain ⟨hp,hq⟩ := (path d).mp hw
  obtain ⟨v,hv,hn,he,hd,hne'⟩ := group d w hp
  have hl := hn.length_le_card
  rw [List.length_map] at hl
  refine ⟨v,hne' hne,by omega,he.trans_lt ht,(path d).mpr ⟨hv,?_⟩⟩
  rw [hd,hq]

theorem uniform_of_controllable [Fintype ι] (h : controllable (fields d)) :
    uniform (fields d) :=
  ⟨Fintype.card ι-1,fun T hT => by rw [← bounded]; exact h T hT⟩
end Translations

end Switching.Physical
