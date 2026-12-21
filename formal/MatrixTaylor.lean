module
public import MCSSStatementBase

public import AffineMatrix

@[expose] public section

/-! Taylor coefficients of a matrix ODE with left and right multiplication.
The tail is an actual continuous factor at zero, for signed arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {l m X : Mat} {F : ℝ → Mat} {n : ℕ} {r : ℝ}

def iter (l m : Mat) : ℕ → Mat → Mat
  | 0, x => x
  | n+1, x => step l m (iter l m n x)

def coeff (l m X : Mat) (n : ℕ) := (n.factorial:ℝ)⁻¹ • iter l m n X

theorem coeff_zero (l m X : Mat) : coeff l m X 0 = X := by simp [coeff,iter]

theorem coeff_next (l m X : Mat) (n : ℕ) :
    coeff l m X (n+1) = ((n:ℝ)+1)⁻¹ • step l m (coeff l m X n) := by
  unfold coeff
  rw [iter,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [step,Matrix.mul_smul,Matrix.smul_mul,← smul_add,smul_smul,mul_inv]

def Solves (l m : Mat) (F : ℝ → Mat) := ∀ r, HasDerivAt F (step l m (F r)) r

theorem Solves.smooth (h : Solves l m F) (n : ℕ) :
    ContDiff ℝ n F := by
  have hd : Differentiable ℝ F := fun r => (h r).differentiableAt
  induction n with
  | zero => simpa using! hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hd,by simp,?_⟩
    erw [show deriv F = fun r => step l m (F r) from funext fun r => (h r).deriv]
    exact (contDiff_const.mul ih).add (ih.mul contDiff_const)

theorem Solves.iter_deriv (h : Solves l m F) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x => iter l m n (F x)) (iter l m (n+1) (F r)) r := by
  induction n with
  | zero => exact h r
  | succ n ih =>
    change HasDerivAt (fun x => step l m (iter l m n (F x)))
      (step l m (iter l m (n+1) (F r))) r
    exact (ih.const_mul l).add (ih.mul_const m)

theorem Solves.ders (h : Solves l m F) (n : ℕ) :
    iteratedDeriv n F = fun r => iter l m n (F r) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun r => (h.iter_deriv n r).deriv

theorem Solves.taylor_next (h : Solves l m F) (n : ℕ) (r : ℝ) :
    taylorWithinEval F (n+1) univ 0 r =
    taylorWithinEval F n univ 0 r + r^(n+1) • coeff l m (F 0) (n+1) := by
  rw [taylorWithinEval_succ,iteratedDerivWithin_univ,h.ders,sub_zero,coeff,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,smul_smul,mul_comm (r^(n+1))]



theorem Solves.tail (h : Solves l m F) (n : ℕ) :
    ∃ g : ℝ → Mat, ContinuousAt g 0 ∧
      ∀ r, F r = taylorWithinEval F n univ 0 r + r^(n+1) • g r := by
  let R := fun x : ℝ => (x^(n+1))⁻¹ • (F x - taylorWithinEval F (n+1) univ 0 x)
  have he : ContinuousAt R 0 := by
    have hh := (taylor_isLittleO_univ (x₀ := 0) (h.smooth (n+1))).tendsto_inv_smul_nhds_zero
    have hz : R 0 = 0 := by simp [R]
    rw [ContinuousAt,hz]
    simpa only [R,sub_zero] using! hh
  refine ⟨fun x => coeff l m (F 0) (n+1) + R x,continuousAt_const.add he,?_⟩
  intro r
  have hr : r^(n+1) • R r = F r - taylorWithinEval F (n+1) univ 0 r := by
    rcases eq_or_ne r 0 with rfl|hn
    · simp [taylorWithinEval_self]
    exact smul_inv_smul₀ (pow_ne_zero _ hn) _
  rw [smul_add,← add_assoc,← h.taylor_next,hr,add_sub_cancel]

end Switching.Two.Affine.Flow
