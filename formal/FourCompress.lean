module
public import MCSSStatementBase

public import FourIntegral

@[expose] public section

/-! Merging an artificial subdivision leaves both moments unchanged.
In particular a bound using actual changes is valid for a list with
arbitrarily many repeated adjacent labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


def agrees (w v : Word) : Prop :=
  duration w = duration v ∧ X w = X v ∧ Y w = Y v ∧ cost w = cost v ∧ gain w = gain v

theorem agrees.cons (h : agrees w v) (d : Piece) : agrees (d::w) (d::v) := by
  rcases h with ⟨ht,hx,hy,hc,hg⟩
  simp [agrees,duration,X,Y,cost,gain,ht,hx,hy,hc,hg]

theorem agrees.trans {p : Word} (h : agrees w v) (h' : agrees v p) : agrees w p :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.1.trans h'.2.2.1,
    h.2.2.2.1.trans h'.2.2.2.1,h.2.2.2.2.trans h'.2.2.2.2⟩

theorem agrees.merge (j : Mode) (h t : ℝ) (w : Word) :
    agrees ((j,h)::(j,t)::w) ((j,h+t)::w) := by
  have he (x : ℝ) (b : Bool) : x+sgn b*h+sgn b*t = x+sgn b*(h+t) := by ring
  refine ⟨by simp [duration,add_assoc],?_,?_,?_,?_⟩
  all_goals
    funext x
    simp only [X,Y,cost,gain,sx,sy,xCost,yGain,he]
  all_goals ring

theorem compress_head (hw : Positive ((j,h)::w)) :
    ∃ t v, Positive ((j,t)::v) ∧ v.length = Physical.changes ((j,h)::w) ∧
      agrees ((j,h)::w) ((j,t)::v) := by
  induction w generalizing j h with
  | nil => exact ⟨h,[],hw,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨m,s⟩ := p
    obtain ⟨hh,hw⟩ := positive_cons.mp hw
    obtain ⟨t,v,hv,hl,ha⟩ := ih hw
    by_cases h₀ : j = m
    · subst m
      refine ⟨h+t,v,positive_cons.mpr ⟨add_pos hh (positive_cons.mp hv).1,
        (positive_cons.mp hv).2⟩,?_,(ha.cons _).trans (.merge _ _ _ _)⟩
      rw [Physical.changes,ite_eq_left rfl,zero_add,hl]
    refine ⟨h,(m,t)::v,positive_cons.mpr ⟨hh,hv⟩,?_,ha.cons _⟩
    rw [Physical.changes,ite_eq_right h₀,List.length_cons,hl,Nat.add_comm]

theorem compress (hw : Positive w) (hne : w ≠ []) :
    ∃ v, Positive v ∧ v ≠ [] ∧ v.length = Physical.changes w+1 ∧ agrees w v := by
  cases w with
  | nil => contradiction
  | cons p w =>
    obtain ⟨j,t⟩ := p
    obtain ⟨s,v,hv,hl,ha⟩ := compress_head hw
    exact ⟨_,hv,List.cons_ne_nil _ _,by rw [List.length_cons,hl],ha⟩

end Switching.Four
