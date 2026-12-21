module
public import MCSSStatementBase

public import DyadicWord
public import SamplePath

@[expose] public section

/-! Finite certificates can be checked in bounded blocks, then joined.
The incoming and outgoing enclosures are checked for exact agreement.
The statement still records the explicit list of dyadic durations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}
variable {A₀ B₀ F₀ : Box}
variable {u v : Vec}
open Sample Two
variable {d f m : ℕ} {l l' : Data} {w : Vec} {i₀ : Kind}

def same (u v : Box) : Bool := decide (u.a = v.a ∧ u.b = v.b ∧ u.e = v.e)
def sameVec (u v : Vec) : Bool := same u.x v.x && same u.y v.y && same u.z v.z

theorem same_iff (u v : Box) : same u v = true ↔ u = v := by
  cases u
  cases v
  simp [same]

theorem sameVec_iff (u v : Vec) : sameVec u v = true ↔ u = v := by
  cases u
  cases v
  simp [sameVec,same_iff,and_assoc]

def inspect (i : Kind) (l : Data) (u v : Vec) (d n : ℕ) : Bool :=
  check i l && decide (elapsed l = d ∧ l.length = n) && sameVec (run l u) v

structure Block (i : Kind) (l : Data) (u v : Vec) (d n : ℕ) : Prop where
  allowed : Legal i (decode l)
  time_eq : time (decode l) = val d
  count : (decode l).length = n
  carries : ∀ p : Col, p 0 = 1 → u.Has p → replay (decode l) p 0 = 1 ∧
    v.Has (replay (decode l) p)

theorem checked (h : inspect i₀ l u v d n = true) : Block i₀ l u v d n := by
  simp only [inspect,Bool.and_eq_true_iff,decide_eq_true_eq,sameVec_iff] at h
  obtain ⟨⟨g,rfl,rfl⟩,rfl⟩ := h
  exact ⟨check_ok g,real_time l,List.length_map _,fun _ hp hu => run_ok g hp hu⟩

theorem replay_add (w w' : List (ℝ × ℝ)) (p : Col) :
    replay (w ++ w') p = replay w' (replay w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    rw [List.cons_append,replay,replay,ih]

theorem time_add (w w' : List (ℝ × ℝ)) :
    time (w ++ w') = time w + time w' := by
  induction w with
  | nil => simp [time]
  | cons e w ih => obtain ⟨a,b⟩ := e; simp [time,ih,add_assoc]

theorem decode_add (l l' : Data) : decode (l ++ l') = decode l ++ decode l' :=
  List.map_append

theorem Block.join (H : Block i₀ l u v d n) (G : Block i₀ l' v w f m) :
    Block i₀ (l ++ l') u w (d+f) (n+m) := by
  constructor
  · intro e he
    rw [decode_add,List.mem_append] at he
    exact he.elim (H.allowed e) (G.allowed e)
  · rw [decode_add,time_add,H.time_eq,G.time_eq,val_add]
  · rw [decode_add,List.length_append,H.count,G.count]
  · intro p hp hu
    rw [decode_add,replay_add]
    obtain ⟨h₁,h₂⟩ := H.carries p hp hu
    exact G.carries _ h₁ h₂

theorem Block.end_state (H : Block i₀ l Vec.zero v d n) :
    (start (decode l)) 0 = 1 ∧ v.Has (start (decode l)) :=
  H.carries initial rfl ⟨Box.has_zero,Box.has_zero,Box.has_zero⟩

end Switching.Certificate.Dyadic
