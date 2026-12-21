module
public import MCSSStatementBase

public import DyadicCube
public import SampleTest

@[expose] public section

/-! Turn the three integer row checks into inequalities on the
uncertainty in the Jacobian, at all durations in the cube. -/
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
variable {r s : ℝ} {z t : State}
variable {W : List (ℝ × ℝ)} {j₀ : Fin 3}
variable {C : Cube} {N D K L : ℕ}

def charge (R J : Rows) (y : Vec) (r : ℕ) (i : Fin 3) :=
  (Vec.dot (R i) y).tight*scale + r*sum3 (fun j => (defectBox R J i j).tight)

theorem row_bound (hk : 0 < K) (hr : 0 < n) (h : K*(i*scale+n*j) < n*scale) :
    val i / val n + val j < 1 / (K:ℝ) := by
  have h₀ : (0:ℝ) < K := by exact_mod_cast hk
  have h₁ : (0:ℝ) < n := by exact_mod_cast hr
  have h₂ : (K:ℝ)*(i*scale+n*j) < n*scale := by exact_mod_cast h
  have h₃ := positive
  unfold val
  field_simp
  linarith only [h₂]

namespace Cube

def J (C : Cube) (u : Vec) := columnsBox u C.cube C.order
def Y (C : Cube) (u : Vec) := third u C.atCenter C.order

noncomputable def U (C : Cube) (u : Vec) := envelope C.inverse (C.J u)
noncomputable def R (C : Cube) := matrix C.inverse

def cheap (C : Cube) (u : Vec) (K : ℕ) : Bool :=
  all3 fun i => decide (K * charge C.inverse (C.J u) (C.Y u) C.r i < C.r*scale)

theorem jac (g : C.safe = true) (hp : p 0 = 1) (hu : u.Has p)
    (ht : t ∈ closedBall C.point (val C.r)) (i j : Fin 3) :
    |(if i = j then 1 else 0) -
    ∑ d, C.R i d * Certificate.row d (jacobian p t j)| ≤ C.U u i j :=
  defect_ok C.inverse (columns_ok hp hu (enclosed ht) ((details g).2.2 _ ht) C.order) i j

theorem correction (g : C.safe = true) (hk : 0 < K) (h : C.cheap u K = true)
    (hp : p 0 = 1) (hu : u.Has p) (i : Fin 3) :
    |Certificate.row i ((asOp C.R) (endpoint p C.point))| / val C.r +
      (∑ j, C.U u i j) < 1/(K:ℝ) := by
  obtain ⟨hr,_,hs⟩ := details g
  have hy : (C.Y u).Encloses (endpoint p C.point) :=
    third_ok hp hu (Vec.enclosed _) (hs _ (mem_closedBall_self hr.le)) C.order
  have h₁ := (applied hy C.inverse i).tight
  have h₂ : 0 < C.r := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  have h₃ := row_bound hk h₂ (i := (Vec.dot (C.inverse i) (C.Y u)).tight)
    (j := sum3 (fun j => (defectBox C.inverse (C.J u) i j).tight))
    (of_decide_eq_true (all3_ok h i))
  rw [sum3_val] at h₃
  exact (add_le_add_left (div_le_div_of_nonneg_right h₁ hr.le) _).trans_lt h₃

end Cube

end Switching.Certificate.Dyadic
