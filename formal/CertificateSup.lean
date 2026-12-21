module
public import MCSSStatementBase

public import CertificateCube

@[expose] public section

/-! The literal maximum of the three row sums in the reproduction
page. Each entry has its own supremum on the closed cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Switching.Certificate
open Set Filter Metric
open scoped Topology

variable {p q x y : State} {F : State → State} {r s : ℝ} {M : Op} {U : Entries}

def entries (F : State → State) (M : Op) (p : State) (r : ℝ) (i j : Fin 3) : Set ℝ :=
  (fun t => |row i (defect F M t (axis j))|) '' closedBall p r

def supremum (F : State → State) (M : Op) (p : State) (r : ℝ) : Entries :=
  fun i j => sSup (entries F M p r i j)

def rowTest (F : State → State) (M : Op) (p : State) (r : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    |row i (M (F p))| / r + bound (supremum F M p r) i

theorem Check.range (h : Check F M p r U) (i j : Fin 3) :
    (entries F M p r i j).Nonempty ∧ U i j ∈ upperBounds (entries F M p r i j) := by
  exact ⟨⟨_,p,mem_closedBall_self h.pos.le,rfl⟩,by
    rintro _ ⟨t,ht,rfl⟩
    exact h.box t ht i j⟩

theorem Check.sup_le (h : Check F M p r U) (i j : Fin 3) :
    supremum F M p r i j ≤ U i j :=
  csSup_le (h.range i j).1 fun _ hx => (h.range i j).2 hx

theorem Check.sup_box (h : Check F M p r U) (ht : x ∈ closedBall p r) :
    encloses (defect F M x) (supremum F M p r) := by
  intro i j
  exact le_csSup ⟨U i j,(h.range i j).2⟩ ⟨x,ht,rfl⟩

theorem Check.row_max (h : Check F M p r U)
    (he : ∀ i, |row i (M (F p))| / r + bound U i < s) :
    rowTest F M p r < s := by
  apply (Finset.sup'_lt_iff _).mpr
  intro i _
  exact lt_of_le_of_lt (add_le_add_right (Finset.sum_le_sum (fun j _ => h.sup_le i j)) _) (he i)

theorem Check.criterion (h : Check F M p r U) : rowTest F M p r < 1 :=
  h.row_max h.ratio

end Switching.Certificate
