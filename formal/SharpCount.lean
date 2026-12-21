module
public import MCSSStatementBase

public import SharpJoin

@[expose] public section

/-! Eliminate redundant cuts before counting positive arcs. An endpoint
word with q positive arcs needs at most 2q+1 legs after compression.
Conversely its compressed positive count is at most (n+1)/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def indicator (u : ℝ) : ℕ := if u = 1 then 1 else 0
@[simp] theorem ind_left : indicator (-1) = 0 := by norm_num [indicator]
@[simp] theorem ind_right : indicator 1 = 1 := by simp [indicator]
theorem indicator_le (u : ℝ) : indicator u ≤ 1 := by unfold indicator; split <;> decide

namespace Trip

def plus : {a b : State} → Trip F C a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (u := u) _ _ w => w.plus + indicator u

def front : {a b : State} → Trip F C a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (u := u) _ _ _ => indicator u

def pieces (w : Trip F C a b) : Kind → ℕ
  | .ends => w.plus
  | .interval => w.len

@[simp] theorem append_plus (w : Trip F C a b) (v : Trip F C b c) :
    (w.append v).plus = w.plus+v.plus := by
  induction w with
  | nil => simp [append,plus]
  | cons _ _ _ ih => simp only [append,plus,ih]; omega

theorem compress (w : Trip F End a b) (h : w.On (Regular F)) :
    ∃ v : Trip F End a b, v.time = w.time ∧ v.len ≤ w.len ∧ v.plus ≤ w.plus ∧
      2*v.plus ≤ v.len+v.front ∧ v.len+v.front ≤ 2*v.plus+1 ∧ v.On (Regular F) := by
  induction w with
  | nil a => exact ⟨.nil a,rfl,le_rfl,le_rfl,by simp [len,front,plus],by simp [len,front,plus],h⟩
  | @cons a b c u hu v w ih =>
    rw [On] at h
    obtain ⟨w',ht,hl,hp,ha,hb,hr⟩ := ih h.2
    cases w' with
    | nil b =>
      refine ⟨.cons hu v (.nil b),by rw [time,ht,time],?_,?_,?_,?_,⟨h.1,hr⟩⟩
      all_goals simp only [len,front,plus] at *; have := indicator_le u; omega
    | @cons b d c x hx r w' =>
      rw [On] at hr
      by_cases he : u = x
      · subst x
        obtain ⟨s,hs,hon⟩ := v.join r (h.1.right u)
        refine ⟨.cons hu s w',?_,?_,?_,ha,hb,⟨hon _ h.1 hr.1,hr.2⟩⟩
        · simp only [time] at ht ⊢; linarith only [ht,hs]
        · exact hl.trans (Nat.le_succ _)
        · exact hp.trans (Nat.le_add_right _ _)
      · have hsum : indicator u+indicator x = 1 := by
          rcases hu with rfl|rfl <;> rcases hx with rfl|rfl <;> simp_all only
            [ind_left,ind_right,zero_add,add_zero,not_true_eq_false]
        refine ⟨.cons hu v (.cons hx r w'),by rw [time,ht,time],Nat.succ_le_succ hl,
          Nat.add_le_add_right hp _,?_,?_,⟨h.1,hr⟩⟩
        all_goals simp only [len,front,plus] at ha hb ⊢; omega

theorem front_le (w : Trip F C a b) : w.front ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons => exact indicator_le _

theorem efficient (w : Trip F End a b) (h : w.On (Regular F)) :
    ∃ v : Trip F End a b, v.time = w.time ∧ v.len ≤ 2*w.plus+1 := by
  obtain ⟨v,ht,_,hp,_,hb,_⟩ := w.compress h
  exact ⟨v,ht,by omega⟩

theorem count (i : Kind) (w : Trip F i.allows a b) (h : w.On (Regular F)) :
    ∃ v : Trip F i.allows a b, v.time = w.time ∧ v.len ≤ w.len ∧
      i.m*(v.pieces i:ℝ) ≤ (w.len:ℝ)+1 := by
  cases i with
  | ends =>
    obtain ⟨v,ht,hl,_,ha,_,_⟩ := compress w h
    refine ⟨v,ht,hl,?_⟩
    change 2*(v.plus:ℝ) ≤ (w.len:ℝ)+1
    have h₁ := v.front_le
    have h₂ : 2*v.plus ≤ w.len+1 := ha.trans (Nat.add_le_add hl h₁)
    exact_mod_cast h₂
  | interval =>
    refine ⟨w,rfl,le_rfl,?_⟩
    change 1*(w.len:ℝ) ≤ (w.len:ℝ)+1
    linarith
end Trip

end Switching.Two
