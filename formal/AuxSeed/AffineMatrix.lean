module

public import AuxSeed.TwoAffine
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Appendix B. The two homogeneous matrices are applied to column
vectors. Only the coordinate calculation uses signed time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics


abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Col := Fin 4 → ℝ

def minus : Mat := !![0,0,0,0; -1,0,0,87; 0,1,13/2,97/2; 0,-1,-1/2,53/2]
def plus : Mat := !![0,0,0,0; 1,0,0,-87; 0,1,-5/2,-81/2; 0,1,1/2,-49/2]
def homogeneous (d : ℝ) (q : State) : Col := ![d,q.1,q.2.1,q.2.2]

theorem matrices (q : State) :
    minus *ᵥ homogeneous 1 q = homogeneous 0 (fields false q) ∧
    plus *ᵥ homogeneous 1 q = homogeneous 0 (fields true q) := by
  obtain ⟨x,y,z⟩ := q
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_four,minus,plus,homogeneous,fields] <;> ring

def forward (r : ℝ) : Mat := exp (r • minus)
def inverse (r : ℝ) : Mat := exp (r • -minus)
def pulled (r : ℝ) : Mat := forward r * plus * inverse r

theorem inverse_eq (r : ℝ) : inverse r = forward (-r) := by
  simp [inverse,forward]

theorem cancel (r : ℝ) : forward r * inverse r = 1 ∧ inverse r * forward r = 1 := by
  rw [inverse_eq]
  unfold forward
  rw [neg_smul,← Matrix.exp_add_of_commute _ _ (Commute.refl (r • minus)).neg_right,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (r • minus)).neg_left]
  simp

def step (l m x : Mat) := l*x+x*m

theorem pulled_deriv (r : ℝ) :
    HasDerivAt pulled (step minus (-minus) (pulled r)) r := by
  have h₁ : HasDerivAt forward (minus * forward r) r := hasDerivAt_exp_smul_const' minus r
  have h₂ : HasDerivAt inverse (inverse r * -minus) r := hasDerivAt_exp_smul_const (-minus) r
  have h := (h₁.mul_const plus).mul h₂
  unfold pulled step
  simpa only [mul_assoc,Pi.mul_def] using! h

theorem inverse_deriv (r : ℝ) :
    HasDerivAt inverse (step (-minus) 0 (inverse r)) r := by
  simp only [step,mul_zero,add_zero]
  exact hasDerivAt_exp_smul_const' (-minus) r

@[simp] theorem pulled_zero : pulled 0 = plus := by simp [pulled,forward,inverse]
@[simp] theorem inverse_zero : inverse 0 = 1 := by simp [inverse]

end ProofSeedSwitching.Two.Affine.Flow
