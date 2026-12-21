module

public import AuxSeed.MatrixSurface
public import AuxSeed.MatrixB
public import AuxSeed.MatrixC

@[expose] public section

/-! The explicit degree-eight matrix polynomials and their actual
remainders. All coefficients come from the ODE recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {M P : Mat} {r s x η w a b c : ℝ} {i j : Fin 4}

def polyB (r : ℝ) :=
  B0 + r^1 • B1 + r^2 • B2 + r^3 • B3 + r^4 • B4 +
    r^5 • B5 + r^6 • B6 + r^7 • B7 + r^8 • B8
def polyC (r : ℝ) :=
  C0 + r^1 • C1 + r^2 • C2 + r^3 • C3 + r^4 • C4 +
    r^5 • C5 + r^6 • C6 + r^7 • C7 + r^8 • C8

theorem add_read (M P : Mat) (a η : ℝ) (i : Fin 4) :
    read (M+a • P) i η 0 = read M i η 0 + a * read P i η 0 := by
  simp only [read, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem add_K (M P : Mat) (a η : ℝ) :
    K (M+a • P) η = K M η + a * K P η := by
  simp only [K,add_read]
  ring

theorem add_J (M P : Mat) (a η : ℝ) :
    J (M+a • P) η = J M η + a * J P η := by
  simp only [J,add_read]
  ring

theorem polyB_tail :
    ∃ g : ℝ → Mat, ContinuousAt g 0 ∧ ∀ r, pulled r = polyB r + r^9 • g r :=
  pulled_expansion

theorem polyC_tail :
    ∃ g : ℝ → Mat, ContinuousAt g 0 ∧ ∀ r, inverse r = polyC r + r^9 • g r :=
  inverse_expansion

theorem analytic_inverse (r : ℝ) : AnalyticAt ℝ inverse r :=
  (NormedSpace.exp_analytic _).comp ((analyticAt_id (𝕜 := ℝ)).smul analyticAt_const)

theorem analytic_forward (r : ℝ) : AnalyticAt ℝ forward r :=
  (NormedSpace.exp_analytic _).comp ((analyticAt_id (𝕜 := ℝ)).smul analyticAt_const)

theorem analytic_pulled (r : ℝ) : AnalyticAt ℝ pulled r :=
  ((analytic_forward r).mul (analyticAt_const (v := plus))).mul (analytic_inverse r)

end ProofSeedSwitching.Two.Affine.Flow
