module
public import MCSSStatementBase

public import SharpModels

@[expose] public section

/-! Evaluation of the constants. We take the positive roots, including
the fourth roots for the alphabet of arbitrary constant amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}


theorem Affine.table : ∃ (J : Shape Affine.model 4) (A : Jet J),
    A.depth = 123196597/11287019520 ∧
    A.threshold .ends = (105815808/3079914925:ℝ)^((1:ℝ)/2) ∧
    A.threshold .interval = (1170450000/295795029397:ℝ)^((1:ℝ)/4) := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := coefficients
  refine ⟨J,A,?_,?_,?_⟩
  · norm_num [Jet.depth,Rstar,Bstar,hν,hd]
  all_goals
    unfold Jet.threshold Cstar criticalPower
    rw [Astar_pow J.νpos.le]
    norm_num [Bstar,hν,hd,Jet.K,hβ,h₁,h₂,Kind.m,Kind.power,Kind.α,Kind.j,timePower,one_div]

theorem Quadratic.table : ∃ (J : Shape Quadratic.model 4) (A : Jet J),
    A.depth = 7/(9*2^29) ∧
    A.threshold .ends = 9216*Real.sqrt 35/175 ∧
    A.threshold .interval = 20*Real.sqrt 7/49 := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := coefficients
  refine ⟨J,A,?_,?_,?_⟩
  · norm_num [Jet.depth,Rstar,Bstar,hν,hd]
  · apply (pow_left_inj₀ (A.threshold_pos .ends).le (by positivity) (kind_pos .ends).ne').mp
    rw [A.threshold_pow,criticalPower,Astar_pow J.νpos.le]
    norm_num [Bstar,hν,hd,Jet.K,hβ,h₁,Kind.m,Kind.power,Kind.α,Kind.j,timePower,div_pow,mul_pow,
      Real.sq_sqrt]
  · apply (pow_left_inj₀ (A.threshold_pos .interval).le (by positivity)
      (kind_pos .interval).ne').mp
    rw [A.threshold_pow,criticalPower,Astar_pow J.νpos.le]
    have hq : (Real.sqrt 7)^4 = 49 := by
      rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num
    norm_num [Bstar,hν,hd,Jet.K,hβ,h₂,Kind.m,Kind.power,Kind.α,Kind.j,timePower,div_pow,mul_pow,hq]

theorem Family.table (k : ℕ) (hk : 4 ≤ k) :
    ∃ (J : Shape (Family.model k) k) (A : Jet J),
      J.ν = 1/2 ∧ A.d = 1 ∧ A.K .ends = 1/12 ∧ A.K .interval = 1/2880 ∧
      A.depth = (1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)/2^(2*k+1) := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := coefficients k hk
  refine ⟨J,A,hν,hd,?_,?_,?_⟩ <;> norm_num [Jet.K,hβ,h₁,h₂,Jet.depth,Rstar,Bstar,hν,hd]

end Switching.Two
