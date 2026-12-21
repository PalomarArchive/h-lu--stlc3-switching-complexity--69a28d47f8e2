module
public import MCSSStatementBase

public import CriticalBudget

@[expose] public section

/-! The two tables and the polynomial corollary in the physical
alphabets. The parameter p of Law is the exponent j−1. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {F : Pair} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}






















theorem Law.complete {j : ℕ} (h : Law V γ P (j-1) R C)
    (hγ : 0 < γ) (hj : 3 ≤ j) : CompleteLaw V γ P j R C :=
  ⟨h,fun _ => h.system.minBudget_eq,h.mixed,h.mixed_miss,
    h.locally_bounded.mono fun _ hb m => ballRadius_real m hb,
    (h.threshold hγ).2,h.power_ball (by omega)⟩

theorem affine_complete :
    CompleteLaw Affine.fields 2 9 3 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    CompleteLaw (blend Affine.fields) (1/2) 9 5 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  ⟨Law.complete affine_law.1 (by norm_num) le_rfl,Law.complete affine_law.2 (by norm_num) (by decide)⟩

theorem quadratic_complete :
    CompleteLaw Quadratic.fields 2 9 3 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    CompleteLaw (blend Quadratic.fields) (1/2) 9 5 (7/(9*2^29)) (20*Real.sqrt 7/49) :=
  ⟨Law.complete quadratic_law.1 (by norm_num) le_rfl,
    Law.complete quadratic_law.2 (by norm_num) (by decide)⟩

theorem family_complete (k : ℕ) (hk : 4 ≤ k) :
    CompleteLaw (Family.fields k) ((k:ℝ)-2) (2*k+1) 3
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    CompleteLaw (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 5
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) := by
  have hh : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨Law.complete (family_law k hk).1 (by linarith) le_rfl,
    Law.complete (family_law k hk).2 (by linarith) (by decide)⟩

theorem arbitrarily_high (x : ℝ) :
    ∃ k : ℕ, 4 ≤ k ∧ x < (k:ℝ)-2 ∧ x < ((k:ℝ)-3)/2 ∧
      CompleteLaw (Family.fields k) ((k:ℝ)-2) (2*k+1) 3
        (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
      CompleteLaw (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 5
        (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 4 (max (x+2) (2*x+3)))
  obtain ⟨hk,hx,hy⟩ := (max_lt_iff.mp hk).imp_right max_lt_iff.mp
  have hk' : 4 ≤ k := by exact_mod_cast hk.le
  exact ⟨k,hk',by linarith,by linarith,family_complete k hk'⟩

end Switching.Physical
