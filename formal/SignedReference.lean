module
public import MCSSStatementBase

public import StrictDensity
public import MixedLimit

@[expose] public section

/-! Signed column of both simulation tables. The positive part belongs
to the radius after optimization, and the cost of the fixed smoothed
profile is strictly larger than the infimum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Smoothing
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {i : Kind} {f : ℝ → ℝ} {ν δ e b : ℝ}

def optimalRef (i : Kind) (b : ℝ) := 1 - 1/b^i.power

theorem ref_exponent (i : Kind) (b : ℝ) :
    optimalRef i b = 1 - b^((1:ℤ)-(i.j:ℤ)) := by
  rw [show (1:ℤ)-(i.j:ℤ) = -(i.power:ℤ) by simp [Kind.j],
    zpow_neg,zpow_natCast,optimalRef,one_div]

theorem ref_negative (i : Kind) (hb : 0 < b) (hl : b < 1) :
    optimalRef i b < 0 := by
  rw [optimalRef,sub_neg,lt_div_iff₀ (pow_pos hb _),one_mul]
  exact pow_lt_one₀ hb.le hl (by cases i <;> decide)

theorem ref_profile {x C : ℝ} (i : Kind) (R : ℝ) (hx : 0 < x) :
    Physical.limitProfile R C i.power (ENNReal.ofReal x) =
      R * max 0 (optimalRef i (x/C)) := by
  rw [Physical.limitProfile_positive _ _ _ hx,optimalRef,div_pow,div_pow,
    div_div_eq_mul_div,one_mul]

def signedModel (i : Kind) (ν e b : ℝ) :=
  1 - expense ν i (density i e) / ((Astar ν i)^i.j*b^i.power)

theorem signed_gap (i : Kind) (hν : 0 < ν) (he : 0 < e) (hb : 0 < b) :
    signedModel i ν e b < optimalRef i b := by
  have h₁ := pow_pos (Astar_pos hν i) i.j
  have h₂ := pow_pos hb i.power
  rw [signedModel,optimalRef,sub_lt_sub_iff_left,div_lt_div_iff₀ h₂ (mul_pos h₁ h₂),one_mul]
  exact mul_lt_mul_of_pos_right (cost i hν he).2.2 h₂

theorem signed_limit (i : Kind) (hν : 0 < ν) (hb : 0 < b) :
    Tendsto (fun e => signedModel i ν e b) (𝓝[>] 0) (𝓝 (optimalRef i b)) := by
  have h := ((vanishing i hν).div_const ((Astar ν i)^i.j*b^i.power)).const_sub 1
  have h₁ := pow_pos (Astar_pos hν i) i.j
  rw [show (Astar ν i)^i.j / ((Astar ν i)^i.j*b^i.power) = 1/b^i.power by field_simp] at h
  exact h

end Switching.Two.Smoothing
