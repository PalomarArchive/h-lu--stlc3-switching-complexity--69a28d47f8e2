module
public import MCSSStatementBase

public import DyadicRows

@[expose] public section

/-! Distinguish translations of points (homogeneous coordinate one)
from the motion of the Jacobian columns (homogeneous coordinate zero). -/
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

theorem plus_action (hp : p 0 = 1) (hu : u.Has p) :
    (action Box.zero Box.one Box.one u).Has (plus *ᵥ p) ∧ (plus *ᵥ p) 0 = 0 := by
  have h₀ : coeff 0 1 = plus := by simp [coeff]
  have hk := formula 0 1 p
  rw [h₀] at hk
  refine ⟨?_,by rw [hk]; rfl⟩
  rw [← h₀]
  exact action_ok Box.has_zero Box.has_one (hp.symm ▸ Box.has_one) hu

theorem minus_action (hp : p 0 = 1) (hu : u.Has p) :
    (action Box.one Box.zero Box.one u).Has (minus *ᵥ p) ∧ (minus *ᵥ p) 0 = 0 := by
  have h₀ : coeff 1 0 = minus := by simp [coeff]
  have hk := formula 1 0 p
  rw [h₀] at hk
  refine ⟨?_,by rw [hk]; rfl⟩
  rw [← h₀]
  exact action_ok Box.has_one Box.has_zero (hp.symm ▸ Box.has_one) hu

theorem plus_step (ha : A₀.Has a) (hh : 88*|a| ≤ 1) (hf : F₀.Has (p 0)) (hu : u.Has p)
    (n : ℕ) : (advance Box.zero A₀ F₀ u n).Has (E plus a *ᵥ p) ∧
      (E plus a *ᵥ p) 0 = p 0 := by
  have h₀ : coeff 0 a = a • plus := by simp [coeff]
  rw [Sample.E,← h₀]
  exact ⟨advance_ok Box.has_zero ha hf hu (by simpa using hh) n,invariant _ _ _⟩

theorem minus_step (ha : A₀.Has a) (hh : 88*|a| ≤ 1) (hf : F₀.Has (p 0)) (hu : u.Has p)
    (n : ℕ) : (advance A₀ Box.zero F₀ u n).Has (E minus a *ᵥ p) ∧
      (E minus a *ᵥ p) 0 = p 0 := by
  have h₀ : coeff a 0 = a • minus := by simp [coeff]
  rw [Sample.E,← h₀]
  exact ⟨advance_ok ha Box.has_zero hf hu (by simpa using hh) n,invariant _ _ _⟩

def Safe (t : State) := ∀ i, 88 * |Certificate.row i t| ≤ 1

def first (u t : Vec) (n : ℕ) := advance .zero t.x .one u n
def second (u t : Vec) (n : ℕ) := advance t.y .zero .one (first u t n) n
def third (u t : Vec) (n : ℕ) := advance .zero t.z .one (second u t n) n

theorem stages (hp : p 0 = 1) (hu : u.Has p) (hv : v.Encloses t) (hs : Safe t) (n : ℕ) :
    let p₁ := E plus t.1 *ᵥ p
    let p₂ := E minus t.2.1 *ᵥ p₁
    let p₃ := E plus t.2.2 *ᵥ p₂
    ((first u v n).Has p₁ ∧ p₁ 0 = 1) ∧
    ((second u v n).Has p₂ ∧ p₂ 0 = 1) ∧
    ((third u v n).Has p₃ ∧ p₃ 0 = 1) := by
  obtain ⟨h₁,k₁⟩ := plus_step (hv 0) (hs 0) (show Box.one.Has (p 0) by
    rw [hp]; exact Box.has_one) hu n
  have a₁ := k₁.trans hp
  obtain ⟨h₂,k₂⟩ := minus_step (hv 1) (hs 1) (F₀ := .one) (by
    rw [a₁]; exact Box.has_one) h₁ n
  have a₂ := k₂.trans a₁
  obtain ⟨h₃,k₃⟩ := plus_step (hv 2) (hs 2) (F₀ := .one) (by
    rw [a₂]; exact Box.has_one) h₂ n
  exact ⟨⟨h₁,a₁⟩,⟨h₂,a₂⟩,h₃,k₃.trans a₂⟩

theorem third_ok (hp : p 0 = 1) (hu : u.Has p) (hv : v.Encloses t) (hs : Safe t) (n : ℕ) :
    (third u v n).Encloses (endpoint p t) := by
  rw [(formulas p t).1]
  exact (stages hp hu hv hs n).2.2.1.project

end Switching.Certificate.Dyadic
