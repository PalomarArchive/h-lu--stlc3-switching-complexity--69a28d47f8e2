import IntegralJoin

/-! Deterministic removal of arbitrary cuts inside a constant control.
The answer uses the actual number of adjacent changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric MeasureTheory
open scoped Topology
variable {F G : Pair} {C : Alphabet} {i : Kind} {k : ℕ}
  {a b c a' b' : State} {u v t L : ℝ}
open Physical

abbrev Table := List (ℝ × ℝ)

def prepend (u t : ℝ) : Table → Table
  | [] => [(u,t)]
  | (v,h)::w => if u = v then (u,t+h)::w else (u,t)::(v,h)::w

def pack : Table → Table
  | [] => []
  | (u,t)::w => prepend u t (pack w)

def jump (u : ℝ) : Table → ℕ
  | [] => 0
  | (v,_)::_ => if u = v then 0 else 1

lemma head (u t : ℝ) (w : Table) : ∃ h z, pack ((u,t)::w) = (u,h)::z := by
  rw [pack]
  cases pack w with
  | nil => exact ⟨_,_,rfl⟩
  | cons a w =>
    obtain ⟨v,h⟩ := a
    rw [prepend]
    split <;> exact ⟨_,_,rfl⟩

lemma jump_pack (u : ℝ) (w : Table) : jump u (pack w) = jump u w := by
  cases w with
  | nil => rfl
  | cons a w =>
    obtain ⟨v,h⟩ := a
    obtain ⟨_,_,he⟩ := head v h w
    rw [he]
    rfl

lemma changes_cons (u t : ℝ) (w : Table) :
    changes ((u,t)::w) = jump u w + changes w := by
  cases w with
  | nil => rfl
  | cons a w =>
    obtain ⟨_,_⟩ := a
    rfl

lemma prepend_count (u t : ℝ) (w : Table) :
    changes (prepend u t w) = jump u w + changes w ∧
    (w ≠ [] → (prepend u t w).length = w.length + jump u w) := by
  cases w with
  | nil => simp [prepend,changes,jump]
  | cons a w =>
    obtain ⟨v,h⟩ := a
    by_cases he : u = v
    · subst v
      simp [prepend,jump,changes_cons]
    simp [prepend,he,jump,changes_cons]

theorem count (w : Table) : changes (pack w) = changes w ∧
    (w ≠ [] → (pack w).length = changes w + 1) := by
  induction w with
  | nil => exact ⟨rfl,by simp⟩
  | cons p w ih =>
    obtain ⟨u,t⟩ := p
    rw [pack,changes_cons,(prepend_count u t (pack w)).1,jump_pack,ih.1]
    refine ⟨rfl,fun _ => ?_⟩
    by_cases hw : w = []
    · subst w; rfl
    have h : pack w ≠ [] := List.ne_nil_of_length_pos (by rw [ih.2 hw]; omega)
    rw [(prepend_count u t (pack w)).2 h,jump_pack,ih.2 hw]
    omega

def live : Table → ℕ
  | [] => 0
  | (u,_)::w => live w + liveCharge u

def q (w : Table) := live (pack w)

lemma live_schedule (w : Trip F C a b) : live w.schedule = w.liveCount := by
  induction w with
  | nil => rfl
  | cons _ _ _ ih => rw [Trip.schedule,live,ih,Trip.liveCount]

lemma binary (w : Table) (hw : ∀ p ∈ w, End p.1) :
    ∀ u : ℝ, End u → 2*live (prepend u t (pack w)) ≤
      changes w + jump u w + 1 + liveCharge u := by
  induction w generalizing t with
  | nil =>
    intro u hu
    rcases hu with rfl|rfl <;> norm_num [pack,prepend,changes,jump,live,liveCharge]
  | cons p w ih =>
    obtain ⟨v,h⟩ := p
    have hv : End v := hw _ List.mem_cons_self
    have hf : ∀ p ∈ w, End p.1 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have hh := ih (t := h) hf v hv
    rw [← pack] at hh
    intro u hu
    obtain ⟨d,z,he⟩ := head v h w
    rw [he] at hh ⊢
    rw [changes_cons,prepend,jump]
    by_cases he' : u = v
    · subst v
      simp only [ite_true,live] at hh ⊢
      omega
    · have hsum : liveCharge u + liveCharge v = 1 := by
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [liveCharge] at *
      simp only [ite_eq_right he',live] at hh ⊢
      omega

lemma live_length (w : Table) : live w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons p w ih =>
    obtain ⟨_,_⟩ := p
    rw [live,List.length_cons]
    exact Nat.add_le_add ih (by unfold liveCharge; split <;> decide)

theorem switches (i : Kind) (w : Table) (hw : ∀ p ∈ w, i.allows p.1) :
    i.m*(q w:ℝ) ≤ (changes w:ℝ)+i.m := by
  cases i with
  | interval =>
    have hh : q w ≤ changes w+1 := by
      by_cases hn : w = []
      · subst w; exact Nat.zero_le _
      exact (live_length _).trans_eq ((count w).2 hn)
    change 1*(q w:ℝ) ≤ (changes w:ℝ)+1
    rw [one_mul]
    exact_mod_cast hh
  | ends =>
    have hh : 2*q w ≤ changes w+2 := by
      cases w with
      | nil => exact Nat.zero_le _
      | cons p w =>
        obtain ⟨u,t⟩ := p
        have h₁ : End u := hw _ List.mem_cons_self
        have h₂ : ∀ p ∈ w, End p.1 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
        have h₃ : liveCharge u ≤ 1 := by unfold liveCharge; split <;> decide
        have h₄ := binary (t := t) w h₂ u h₁
        rw [q,pack,changes_cons]
        omega
    change 2*(q w:ℝ) ≤ (changes w:ℝ)+2
    exact_mod_cast hh

end Switching.Two.Reduction
