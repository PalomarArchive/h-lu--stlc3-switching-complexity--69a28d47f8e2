module
public import MCSSStatementBase

public import DyadicBlocks

@[expose] public section

/-! Evaluating the constant matrix and bounding its operator norm in
the same sup norm as the real-valued contraction test. -/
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
variable {r s : ℝ} {z t : State} {J : Fin 3 → Vec}

def sum3 (f : Fin 3 → ℕ) := f 0+f 1+f 2

theorem sum3_val (f : Fin 3 → ℕ) : val (sum3 f) = ∑ i, val (f i) := by
  rw [sum3,val_add,val_add,Fin.sum_univ_three]

theorem sum3_ge (f : Fin 3 → ℕ) (i : Fin 3) : val (f i) ≤ val (sum3 f) := by
  rw [sum3_val]
  exact Finset.single_le_sum (fun j _ => val_nonneg (f j)) (Finset.mem_univ i)

namespace Vec

def get (u : Vec) : Fin 3 → Box := ![u.x,u.y,u.z]

noncomputable def point (u : Vec) : State := (u.x.center,u.y.center,u.z.center)
def Encloses (u : Vec) (q : State) := ∀ j, (u.get j).Has (Certificate.row j q)

theorem point_apply (u : Vec) (i : Fin 3) : Certificate.row i u.point = (u.get i).center := by
  fin_cases i <;> rfl

theorem enclosed (u : Vec) : u.Encloses u.point := by
  intro j
  rw [point_apply]
  exact Box.has_center _

theorem Has.project (hu : u.Has p) : u.Encloses (state p) := by
  intro j
  fin_cases j
  · exact hu.1
  · exact hu.2.1
  · exact hu.2.2

theorem row_le (u : Vec) :
    ∑ j, |(u.get j).center| ≤ val u.upper := by
  rw [Fin.sum_univ_three,upper,val_add,val_add]
  apply add_le_add
  · exact add_le_add (Box.has_center _).upper (Box.has_center _).upper
  · exact (Box.has_center _).upper

def dot (u v : Vec) :=
  ((u.x.mul v.x).add (u.y.mul v.y)).add (u.z.mul v.z)

theorem dot_ok (hu : u.Encloses t) (v : Vec) :
    (dot v u).Has (∑ j, (v.get j).center * Certificate.row j t) := by
  rw [Fin.sum_univ_three]
  exact (((Box.has_center _).mul (hu 0)).add ((Box.has_center _).mul (hu 1))).add
    ((Box.has_center _).mul (hu 2))

end Vec

abbrev Rows := Fin 3 → Vec

noncomputable def matrix (R : Rows) : Entries := fun i j => ((R i).get j).center

def mass (R : Rows) := sum3 fun i => (R i).upper

theorem matrix_le (R : Rows) : ‖Sample.asOp (matrix R)‖ ≤ val (mass R) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (val_nonneg _)
  intro t
  rw [by_rows]
  intro i
  rw [asOp_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h₀ := (Vec.row_le (R i)).trans (sum3_ge (fun j => (R j).upper) i)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (norm_nonneg t))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((by_rows t _).mp le_rfl j) (abs_nonneg _)

theorem applied (hu : u.Encloses t) (R : Rows) (i : Fin 3) :
    (Vec.dot (R i) u).Has (Certificate.row i (Sample.asOp (matrix R) t)) := by
  rw [asOp_apply]
  exact Vec.dot_ok hu _

end Switching.Certificate.Dyadic
