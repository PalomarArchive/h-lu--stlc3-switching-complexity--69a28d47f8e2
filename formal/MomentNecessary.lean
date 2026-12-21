module
public import MCSSStatementBase

public import MomentExtraction

@[expose] public section

/-! The critical active count μ* and the two successive inequalities
for negative depth in Section 4. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

namespace Jet
variable (A : Jet J)

def criticalRate (i : Kind) :=
  (A.K i*(Astar J.ν i)^i.j/(A.d*Bstar J.ν k))^((i.power:ℝ)⁻¹)

theorem criticalRate_pos (i : Kind) : 0 < A.criticalRate i :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (A.Kpos i) (pow_pos (Astar_pos J.νpos i) _))
    (mul_pos A.dpos (Bstar_pos J.νpos k))) _

theorem criticalRate_eq (i : Kind) :
    A.threshold i = i.m*2^(gamma k i)*A.criticalRate i :=
  Cstar_factored J.νpos A.dpos (A.Kpos i) k i

theorem critical_yield (i : Kind) (hμ : 0 < μ) :
    A.yieldRate i (μ^i.power) = A.d*(1-(A.criticalRate i/μ)^i.power) := by
  have hK := A.Kpos i
  have hd := A.dpos
  have hA := Astar_pos J.νpos i
  have hB := Bstar_pos J.νpos k
  rw [yieldRate,div_pow,criticalRate,Real.rpow_inv_natCast_pow (by positivity) (kind_pos i).ne']
  field_simp

theorem yield_monotone (i : Kind) (ha : 0 < a) (hb : a ≤ b) :
    A.yieldRate i a ≤ A.yieldRate i b := by
  have hB := Bstar_pos J.νpos k
  have hA := Astar_pos J.νpos i
  have hK := A.Kpos i
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hB)
    (mul_le_mul_of_nonneg_right hb hB.le)

theorem moment_charge (i : Kind) (hμ : 0 < μ)
    (hb : B ≤ Bstar J.ν k*(a/Astar J.ν i)^i.j) :
    A.d*B-A.K i*a^i.j/μ^i.power ≤ A.yieldRate i (μ^i.power)*B := by
  have hA := Astar_pos J.νpos i
  have hB := Bstar_pos J.νpos k
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hA _)] at hb
  rw [yieldRate,sub_mul]
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb (A.Kpos i).le]

theorem critical_necessary (i : Kind) (hμ : 0 < μ) (h : 0 ≤ A.yieldRate i (μ^i.power)) :
    A.criticalRate i ≤ μ := by
  rw [A.critical_yield i hμ] at h
  by_contra! hh
  have hp := one_lt_pow₀ ((one_lt_div hμ).mpr hh) (kind_pos i).ne'
  exact (mul_neg_of_pos_of_neg A.dpos (sub_neg.mpr hp)).not_ge h
end Jet

end Switching.Two
