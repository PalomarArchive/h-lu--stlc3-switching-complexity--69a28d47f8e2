module
public import MCSSStatementBase

public import DyadicAction

@[expose] public section

/-! Enclosure for the action of a matrix exponential. The second
component of the recurrence contains the last retained Taylor term.
Its upper bound covers all omitted terms. -/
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

def sums (A B F : Box) (u : Vec) : ℕ → Vec × Vec
  | 0 => (u,u)
  | n+1 =>
    let r := sums A B F u n
    let d := (action A B (if n = 0 then F else Box.zero) r.2).quo (n+1)
    (r.1.add d,d)

def advance (A B F : Box) (u : Vec) (n : ℕ) :=
  let r := sums A B F u (n+1)
  r.1.pad r.2.upper

theorem zero_head (a b : ℝ) (p : Col) (n : ℕ) : term (coeff a b) p (n+1) 0 = 0 := by
  rw [term_succ,formula,Pi.smul_apply]
  change _ * (0 : ℝ) = 0
  rw [mul_zero]

theorem invariant (a b : ℝ) (p : Col) : (exp (coeff a b) *ᵥ p) 0 = p 0 := by
  have he : Sample.evolves (coeff a b) (fun q => a • Two.Affine.fields false q+b • Two.Affine.fields true q) := by
    intro q
    rw [coeff,add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,(matrices q).1,(matrices q).2]
    funext i
    fin_cases i
    · change a*0+b*0 = 0
      ring
    all_goals rfl
  simpa [Sample.E] using he.leading p 1

theorem sums_ok (ha : A₀.Has a) (hb : B₀.Has b) (hf : F₀.Has (p 0))
    (hu : u.Has p) (n : ℕ) :
    (sums A₀ B₀ F₀ u n).1.Has (series (coeff a b) p n) ∧
    (sums A₀ B₀ F₀ u n).2.Has (term (coeff a b) p n) := by
  induction n with
  | zero =>
    rw [series_zero,term_zero]
    exact ⟨hu,hu⟩
  | succ n ih =>
    have hd : (if n = 0 then F₀ else Box.zero).Has (term (coeff a b) p n 0) := by
      cases n with
      | zero => simpa using hf
      | succ n => rw [zero_head,ite_eq_right (by omega)]; exact Box.has_zero
    have he := (action_ok ha hb hd ih.2).quo (Nat.succ_pos n)
    rw [Nat.cast_succ,← term_succ] at he
    rw [series_succ]
    exact ⟨ih.1.add he,he⟩

theorem advance_ok (ha : A₀.Has a) (hb : B₀.Has b) (hf : F₀.Has (p 0))
    (hu : u.Has p) (h : 88*(|a|+|b|) ≤ 1) (n : ℕ) :
    (advance A₀ B₀ F₀ u n).Has (exp (coeff a b) *ᵥ p) := by
  obtain ⟨h₁,h₂⟩ := sums_ok ha hb hf hu (n+1)
  exact h₁.pad ((tail (norm_coeff h) p (Nat.succ_pos n)).trans (h₂.norm (zero_head _ _ _ _)))

end Switching.Certificate.Dyadic
