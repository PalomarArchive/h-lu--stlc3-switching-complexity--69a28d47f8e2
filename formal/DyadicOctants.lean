module
public import MCSSStatementBase

public import DyadicHalves

@[expose] public section

/-! Independent enclosures of the row test used in the supplement.
For each entry, the maximum error is taken before the row sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
variable {W : List (ℝ × ℝ)} {R : Rows} {j₀ : Fin 3}
variable {C : Cube} {N D K L : ℕ}

theorem fractional (hk : 0 < K) (hr : 0 < n) (h : K*(i*scale+n*j) < L*(n*scale)) :
    val i / val n + val j < (L:ℝ)/K := by
  have h₀ : (0:ℝ) < K := by exact_mod_cast hk
  have h₁ : (0:ℝ) < n := by exact_mod_cast hr
  have h₂ : (K:ℝ)*(i*scale+n*j) < L*(n*scale) := by exact_mod_cast h
  have h₃ := positive
  unfold val
  field_simp
  linarith only [h₂]

namespace Cube

def localJ (C : Cube) (u : Vec) (b : Corner) := columnsBox u.reduce (C.sectionBox b) C.order

def error (C : Cube) (u : Vec) (i j : Fin 3) :=
  max8 fun b => (defectBox C.inverse (C.localJ u b) i j).tight

noncomputable def refined (C : Cube) (u : Vec) : Entries := fun i j => val (C.error u i j)

def testRow (C : Cube) (u : Vec) (L K : ℕ) (i : Fin 3) : Bool :=
  let correction := (Vec.dot (C.inverse i) (C.Y u.reduce)).tight
  decide (K*(correction*scale+C.r*sum3 (C.error u i)) < L*(C.r*scale))

def testRows (C : Cube) (u : Vec) (L K : ℕ) : Bool :=
  decide (C.r/2+C.r/2 = C.r ∧ 0 < K) && all3 (C.testRow u L K)

theorem refined_jac (g : C.safe = true) (hg : C.testRows u L K = true)
    (hp : p 0 = 1) (hu : u.Has p)
    (ht : t ∈ closedBall C.point (val C.r)) (i j : Fin 3) :
    |(if i = j then 1 else 0) -
    ∑ d, C.R i d * Certificate.row d (jacobian p t j)| ≤ C.refined u i j := by
  obtain ⟨he,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1
  obtain ⟨b,hb⟩ := cover g he ht
  have h := columns_ok hp hu.reduce hb ((details g).2.2 _ ht) C.order
  apply (defect_ok C.inverse h i j).trans
  exact val_mono (max8_le (fun b' => (defectBox C.inverse (C.localJ u b') i j).tight) b)

theorem refined_row (g : C.safe = true) (hg : C.testRows u L K = true)
    (hp : p 0 = 1) (hu : u.Has p) (i : Fin 3) :
    |Certificate.row i ((asOp C.R) (endpoint p C.point))| / val C.r +
      (∑ j, C.refined u i j) < (L:ℝ)/K := by
  obtain ⟨hr,_,hs⟩ := details g
  have hy : (C.Y u.reduce).Encloses (endpoint p C.point) :=
    third_ok hp hu.reduce (Vec.enclosed _) (hs _ (mem_closedBall_self hr.le)) C.order
  have h₁ := (applied hy C.inverse i).tight
  have h₂ : 0 < C.r := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  obtain ⟨h₀,h⟩ := Bool.and_eq_true_iff.mp hg
  have h₃ := fractional (of_decide_eq_true h₀).2 h₂
    (i := (Vec.dot (C.inverse i) (C.Y u.reduce)).tight)
    (j := sum3 (C.error u i)) (L := L) (of_decide_eq_true (all3_ok h i))
  rw [sum3_val] at h₃
  exact (add_le_add_left (div_le_div_of_nonneg_right h₁ hr.le) _).trans_lt h₃

end Cube

end Switching.Certificate.Dyadic
