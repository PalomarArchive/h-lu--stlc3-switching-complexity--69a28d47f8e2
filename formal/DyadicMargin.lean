module
public import MCSSStatementBase

public import DyadicCorrection

@[expose] public section

/-! Quantitative margins for each sample. K bounds the reciprocal
contraction test, L specifies the guaranteed target radius 1/L. -/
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
variable {C : Cube} {N D K L : ℕ}

theorem margin {F : State → State} {M : Op} {U : Entries}
    (hr : 0 < r) (hL : 0 < (L:ℝ))
    (hb : 2*(1+‖M‖) ≤ r*L)
    (h : ∀ i, |Certificate.row i (M (F t))| / r + bound U i < 1/2) :
    1/(L:ℝ) < cover F M t r U := by
  have h₁ : cost F M t r U < r/2 := by
    apply (Finset.sup'_lt_iff _).mpr
    intro i _
    have h₂ := mul_lt_mul_of_pos_right (h i) hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne'] at h₂
    unfold Check.expense
    linarith
  rw [cover,lt_div_iff₀ (by positivity),div_mul_eq_mul_div,div_lt_iff₀ hL]
  nlinarith only [hb,mul_lt_mul_of_pos_right h₁ hL]

theorem reciprocal (h : 2 ≤ K) : 0 < K ∧ 1/(K:ℝ) ≤ 1/2 := by
  exact ⟨by omega,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)⟩

theorem mass_bound (C : Cube) (h : 2*(scale + mass C.inverse) ≤ C.r*L) :
    2*(1+‖asOp C.R‖) ≤ val C.r*L := by
  have h₁ := val_mono h
  rw [mul_comm (2:ℕ),val_mul,val_mul,val_add,val_scale,Nat.cast_ofNat] at h₁
  have h₂ : ‖asOp C.R‖ ≤ val (mass C.inverse) := matrix_le _
  linarith

structure Pass (C : Cube) (u : Vec) (d K L N D : ℕ) : Prop where
  safe : C.safe = true
  cheap : C.cheap u K = true
  factor : 2 ≤ K
  bound : 2*(scale+mass C.inverse) ≤ C.r*L
  positiveL : 0 < L
  doubling : C.boundTime d < 2*d
  strict : C.boundTime d * D < N*scale
  positiveD : 0 < D

def certify (C : Cube) (u : Vec) (d K L N D : ℕ) : Bool :=
  C.safe && C.cheap u K && decide (2 ≤ K ∧ 2*(scale+mass C.inverse) ≤ C.r*L ∧
    0 < L ∧ C.boundTime d < 2*d ∧ C.boundTime d * D < N*scale ∧ 0 < D)

theorem accept (h : certify C u d K L N D = true) : Pass C u d K L N D := by
  simp only [certify,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

namespace Pass

theorem time_limit (h : Pass C u d K L N D) :
    val d + (total C.point + 3*val C.r) < 2*val d ∧
    val d + (total C.point + 3*val C.r) < N/(D:ℝ) := by
  rw [← Cube.terminal_time]
  have h₁ := val_strict h.doubling
  rw [mul_comm (2:ℕ),val_mul,Nat.cast_ofNat,mul_comm] at h₁
  have h₂ := val_strict h.strict
  rw [mul_comm N,val_mul,val_mul,val_scale,one_mul] at h₂
  exact ⟨h₁,(lt_div_iff₀ (by exact_mod_cast h.positiveD)).mpr h₂⟩

end Pass

end Switching.Certificate.Dyadic
