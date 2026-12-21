module
public import MCSSStatementBase

public import DyadicJacobian

@[expose] public section

/-! Positive duration intervals in the original clock. Tick values in
a closing certificate now use the full working denominator 2^1152. -/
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
variable {W : List (ℝ × ℝ)} {R : Rows} {j₀ : Fin 3}

def all3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2

theorem all3_ok {f : Fin 3 → Bool} (h : all3 f = true) : ∀ j, f j = true := by
  simp only [all3,Bool.and_eq_true_iff] at h
  intro j
  fin_cases j
  · exact h.1.1
  · exact h.1.2
  · exact h.2

structure Cube where
  times : Fin 3 → ℕ
  r : ℕ
  order : ℕ
  inverse : Rows

namespace Cube
variable {C : Cube}

def atCenter (C : Cube) : Vec :=
  ⟨.fixed (C.times 0),.fixed (C.times 1),.fixed (C.times 2)⟩

noncomputable def point (C : Cube) := C.atCenter.point

def cube (C : Cube) := C.atCenter.pad C.r

def safe (C : Cube) : Bool :=
  decide (0 < C.r) && all3 fun j => decide (C.r < C.times j ∧ 88*(C.times j+C.r) ≤ scale)

def boundTime (C : Cube) (d : ℕ) := d+(sum3 C.times + 3*C.r)

theorem atCenter_get (C : Cube) (j : Fin 3) : C.atCenter.get j = .fixed (C.times j) := by
  fin_cases j <;> rfl

theorem coords (C : Cube) (j : Fin 3) : Certificate.row j C.point = val (C.times j) := by
  rw [point,Vec.point_apply,atCenter_get]
  change val (C.times j)-val 0 = _
  rw [val_zero,sub_zero]

theorem terminal_time (C : Cube) (d : ℕ) :
    val (C.boundTime d) = val d + (total C.point + 3*val C.r) := by
  have h₀ : C.point.1 = val (C.times 0) := C.coords 0
  have h₁ : C.point.2.1 = val (C.times 1) := C.coords 1
  have h₂ : C.point.2.2 = val (C.times 2) := C.coords 2
  simp only [boundTime,val_add,sum3,total,h₀,h₁,h₂]
  rw [mul_comm (3:ℕ),val_mul,Nat.cast_ofNat,mul_comm (val C.r)]

theorem cube_get (C : Cube) (j : Fin 3) :
    C.cube.get j = (Box.fixed (C.times j)).pad C.r := by
  fin_cases j <;> rfl

theorem enclosed (ht : t ∈ closedBall C.point (val C.r)) : C.cube.Encloses t := by
  rw [mem_closedBall,dist_eq_norm,by_rows] at ht
  intro j
  have h := ht j
  rw [map_sub,coords] at h
  rw [cube_get]
  exact (Box.has_fixed _).pad h

theorem details (g : C.safe = true) : 0 < val C.r ∧
    (∀ i, val C.r < Certificate.row i C.point) ∧
    ∀ t ∈ closedBall C.point (val C.r), Safe t := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp g
  have h₃ (j : Fin 3) : C.r < C.times j ∧ 88*(C.times j+C.r) ≤ scale :=
    of_decide_eq_true (all3_ok h₂ j)
  refine ⟨val_pos (of_decide_eq_true h₁),fun i => (val_strict (h₃ i).1).trans_eq
    (C.coords i).symm,?_⟩
  intro t ht i
  have hx := enclosed ht i
  rw [cube_get] at hx
  have hf := hx.upper
  simp only [Box.upper,Box.pad,Box.fixed,add_zero,zero_add,val_add] at hf
  exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 88)).trans
    (val_small (h₃ i).2)

end Cube

end Switching.Certificate.Dyadic
