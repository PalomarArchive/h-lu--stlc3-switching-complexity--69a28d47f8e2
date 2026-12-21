module
public import MCSSStatementBase

public import SampleFlow

@[expose] public section

/-! Taylor terms acting on a column. As soon as at least one
nonconstant term has been retained and the matrix norm is at most
one, the entire omitted tail has norm at most the last retained term. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}

noncomputable def term (A : Mat) (p : Col) (n : ℕ) :=
  (n.factorial : ℝ)⁻¹ • (A^n *ᵥ p)

noncomputable def series (A : Mat) (p : Col) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), term A p j

@[simp] theorem term_zero (A : Mat) (p : Col) : term A p 0 = p := by simp [term]
@[simp] theorem series_zero (A : Mat) (p : Col) : series A p 0 = p := by simp [series]

theorem term_succ (A : Mat) (p : Col) (n : ℕ) :
    term A p (n+1) = ((n:ℝ)+1)⁻¹ • (A *ᵥ term A p n) := by
  rw [term,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_inv,mulVec_smul,smul_smul,mulVec_mulVec,pow_succ']

theorem series_succ (A : Mat) (p : Col) (n : ℕ) :
    series A p (n+1) = series A p n + term A p (n+1) := Finset.sum_range_succ _ _

theorem hasSum (A : Mat) (p : Col) : HasSum (term A p) (exp A *ᵥ p) := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Sample.right p) (Sample.right p).continuous
  simpa only [term,Function.comp_def,map_smul,Sample.right_apply] using! h

theorem term_half (g : ‖A‖ ≤ 1) (p : Col) (hn : 0 < n) :
    ‖term A p (n+1)‖ ≤ 1/2 * ‖term A p n‖ := by
  rw [term_succ,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h₁ : (n:ℝ) ≥ 1 := by exact_mod_cast hn
  apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_of_le_one_left (norm_nonneg _) g)

theorem tail (g : ‖A‖ ≤ 1) (p : Col) (hn : 0 < n) :
    ‖exp A *ᵥ p - series A p n‖ ≤ ‖term A p n‖ := by
  have hs := (hasSum_nat_add_iff' (n+1)).mpr (hasSum A p)
  have hc := (hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right
    (1/2 * ‖term A p n‖)
  rw [show (1-1/2:ℝ)⁻¹ * (1/2 * ‖term A p n‖) = ‖term A p n‖ by ring] at hc
  apply hs.norm_le_of_bounded hc
  intro k
  induction k with
  | zero => simpa using term_half g p hn
  | succ k ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc]
    exact (term_half g p (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem norms : ‖minus‖ ≤ 88 ∧ ‖plus‖ ≤ 88 := by
  constructor <;> rw [Matrix.linfty_opNorm_def] <;>
    rw [← NNReal.coe_ofNat (n := 88),NNReal.coe_le_coe] <;>
    apply Finset.sup_le <;> intro i _ <;> apply NNReal.coe_le_coe.mp <;> fin_cases i <;>
    norm_num [minus,plus,Fin.sum_univ_four,Real.norm_eq_abs]

noncomputable def coeff (a b : ℝ) := a • minus+b • plus

theorem norm_coeff (g : 88*(|a|+|b|) ≤ 1) : ‖coeff a b‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left norms.1 (abs_nonneg a))
    (mul_le_mul_of_nonneg_left norms.2 (abs_nonneg b))).trans (by linarith)

end Switching.Certificate.Dyadic
