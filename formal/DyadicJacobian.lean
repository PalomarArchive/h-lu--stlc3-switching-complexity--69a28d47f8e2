module
public import MCSSStatementBase

public import DyadicMotion

@[expose] public section

/-! Column enclosures throughout the duration cube, followed by row
enclosures for the residual of the fixed approximate inverse. -/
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

def columnsBox (u t : Vec) (n : ℕ) : Rows :=
  let p₁ := action .zero .one .one (first u t n)
  let p₂ := action .one .zero .one (second u t n)
  let p₃ := action .zero .one .one (third u t n)
  ![advance .zero t.z .zero (advance t.y .zero .zero p₁ n) n,
    advance .zero t.z .zero p₂ n,p₃]

theorem columns_ok (hp : p 0 = 1) (hu : u.Has p) (hv : v.Encloses t) (hs : Safe t)
    (n : ℕ) (j : Fin 3) : (columnsBox u v n j).Encloses (jacobian p t j) := by
  obtain ⟨⟨h₁,k₁⟩,⟨h₂,k₂⟩,h₃,k₃⟩ := stages hp hu hv hs n
  obtain ⟨p₁,a₁⟩ := plus_action k₁ h₁
  obtain ⟨p₂,a₂⟩ := minus_action k₂ h₂
  obtain ⟨p₃,_⟩ := plus_action k₃ h₃
  obtain ⟨g₁,d₁⟩ := minus_step (hv 1) (hs 1) (F₀ := .zero)
    (by rw [a₁]; exact Box.has_zero) p₁ n
  have m₁ := (plus_step (hv 2) (hs 2) (F₀ := .zero)
    (by rw [d₁,a₁]; exact Box.has_zero) g₁ n).1
  have m₂ := (plus_step (hv 2) (hs 2) (F₀ := .zero)
    (by rw [a₂]; exact Box.has_zero) p₂ n).1
  rw [← Sample.action]
  fin_cases j
  · erw [(formulas p t).2.1]
    exact m₁.project
  · erw [(formulas p t).2.2.1]
    exact m₂.project
  · erw [(formulas p t).2.2.2]
    exact p₃.project

def defectBox (R J : Rows) (i j : Fin 3) : Box :=
  (if i = j then Box.one else Box.zero).add (Vec.dot (R i) (J j)).neg

noncomputable def envelope (R J : Rows) : Entries :=
  fun i j => val (defectBox R J i j).tight

theorem defect_ok (R : Rows) (hj : ∀ j, (J j).Encloses (jacobian p t j)) (i j : Fin 3) :
    |(if i = j then 1 else 0) -
      ∑ k, matrix R i k * Certificate.row k (jacobian p t j)| ≤ envelope R J i j := by
  have h₀ : (if i = j then Box.one else Box.zero).Has (if i = j then 1 else 0) := by
    split
    · exact Box.has_one
    · exact Box.has_zero
  rw [sub_eq_add_neg]
  exact (h₀.add ((Vec.dot_ok (hj j) (R i)).neg)).tight

end Switching.Certificate.Dyadic
