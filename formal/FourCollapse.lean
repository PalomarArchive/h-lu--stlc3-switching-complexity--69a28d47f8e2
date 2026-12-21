module
public import MCSSStatementBase

public import FourCompress

@[expose] public section

/-! Deterministic removal of redundant labelled subdivisions.
The representative and its length depend only on the given word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def combine : Piece → Word → ℝ × Word
  | d,[] => (d.2,[])
  | d,e::w =>
    let (t,v) := combine e w
    if d.1 = e.1 then (d.2+t,v) else (d.2,(e.1,t)::v)

def collapse : Word → Word
  | [] => []
  | d::w =>
    let (t,v) := combine d w
    (d.1,t)::v

theorem combine_spec (hw : Positive (d::w)) :
    let (t,v) := combine d w
    Positive ((d.1,t)::v) ∧ v.length = Physical.changes (d::w) ∧ agrees (d::w) ((d.1,t)::v) := by
  induction w generalizing d with
  | nil => exact ⟨hw,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons e w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    obtain ⟨hv,hl,ha⟩ := ih hw
    rw [combine,Physical.changes]
    dsimp only
    by_cases h : d.1 = e.1
    · rw [ite_eq_left h,ite_eq_left h,zero_add,h]
      refine ⟨positive_cons.mpr
        ⟨add_pos hd (positive_cons.mp hv).1,(positive_cons.mp hv).2⟩,hl,?_⟩
      have he : d = (e.1,d.2) := by rw [← h]
      nth_rw 1 [he]
      exact (ha.cons (e.1,d.2)).trans (.merge _ _ _ _)
    rw [ite_eq_right h,ite_eq_right h]
    exact ⟨positive_cons.mpr ⟨hd,hv⟩,by rw [List.length_cons,hl,Nat.add_comm],ha.cons _⟩

theorem collapse_spec (hw : Positive w) (hne : w ≠ []) :
    Positive (collapse w) ∧ (collapse w).length = Physical.changes w+1 ∧ agrees w (collapse w) := by
  cases w with
  | nil => contradiction
  | cons d w =>
    obtain ⟨hv,hl,ha⟩ := combine_spec hw
    refine ⟨hv,?_,ha⟩
    rw [collapse,List.length_cons,hl]

end Groups

end Switching.Four
