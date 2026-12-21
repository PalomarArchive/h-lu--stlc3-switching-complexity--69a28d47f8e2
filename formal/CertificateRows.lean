module
public import MCSSStatementBase

public import SwitchFlows
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Row sums for the sup norm on triples. The bounds in the reproduction
page are separate for each output coordinate, including the correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Switching.Certificate
open Set Filter Metric
open scoped Topology NNReal

abbrev Op := State →L[ℝ] State
abbrev Entries := Fin 3 → Fin 3 → ℝ
variable {p q x y : State} {F : State → State} {r s : ℝ} {M A : Op} {U : Entries}

def row : Fin 3 → State →L[ℝ] ℝ := ![px,py,pz]
def axis : Fin 3 → State := ![(1,0,0),(0,1,0),(0,0,1)]
def bound (U : Entries) (i : Fin 3) := ∑ j, U i j
def encloses (A : Op) (U : Entries) := ∀ i j, |row i (A (axis j))| ≤ U i j

theorem by_rows (x : State) (r : ℝ) : ‖x‖ ≤ r ↔ ∀ i, |row i x| ≤ r := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem by_rows_lt (x : State) (r : ℝ) : ‖x‖ < r ↔ ∀ i, |row i x| < r := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem coordinates (x : State) : (∑ j, row j x • axis j) = x := by
  rw [Fin.sum_univ_three]
  change x.1 • ((1,0,0) : State)+x.2.1 • ((0,1,0) : State)+
    x.2.2 • ((0,0,1) : State) = x
  ext <;> simp

theorem encloses.nonneg (h : encloses A U) (i : Fin 3) : 0 ≤ bound U i :=
  Finset.sum_nonneg fun j _ => (abs_nonneg _).trans (h i j)

theorem encloses.operator (h : encloses A U) (i : Fin 3) :
    ‖(row i).comp A‖ ≤ bound U i := by
  apply ContinuousLinearMap.opNorm_le_bound _ (h.nonneg i)
  intro x
  conv_lhs => rw [← coordinates x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [bound,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [map_smul,norm_smul,mul_comm,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (h i j) ((by_rows x _).mp le_rfl j) (abs_nonneg _)
    ((abs_nonneg _).trans (h i j))

end Switching.Certificate
