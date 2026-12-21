module
public import MCSSStatementBase

public import MCSSLaws

@[expose] public section

/-! Elementary comparisons made on page 3. The bound on K₀ is
the algebraic consequence of the stated inequality. No result on the other
manuscript's trajectories is used in the proof of the two-field laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology

theorem signed_pair (F : Pair) (u : ℝ) (hu : |u| ≤ 1) :
    ∃ p : Weight, p.val = (1+u)/2 ∧ ∀ q, blend F p q =
      (1/2:ℝ) • (F false q + F true q) + u • ((1/2:ℝ) • (F true q - F false q)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  refine ⟨⟨(1+u)/2,by constructor <;> linarith⟩,rfl,fun q => ?_⟩
  simp only [blend]
  module

theorem drift_zero :
    (1/2:ℝ) • (Affine.fields false 0 + Affine.fields true 0) = 0 ∧
    (1/2:ℝ) • (Quadratic.fields false 0 + Quadratic.fields true 0) = 0 := by
  change (1/2:ℝ) • (Affine.fields false (0,0,0) + Affine.fields true (0,0,0)) = 0 ∧
    (1/2:ℝ) • (Quadratic.fields false (0,0,0) + Quadratic.fields true (0,0,0)) = 0
  constructor <;> ext <;> norm_num [Affine.fields,Quadratic.fields]

theorem projected_quadratic :
    (∫ s in (0:ℝ)..1, s^2-s+1/6) = 0 ∧
    (∫ s in (0:ℝ)..1, s*(s^2-s+1/6)) = 0 := by
  have h (s : ℝ) : HasDerivAt (fun x : ℝ => x^3/3-x^2/2+x/6) (s^2-s+1/6) s := by
    have hd := hasDerivAt_id' s
    apply ((((hd.fun_pow 3).div_const 3).fun_sub
      ((hd.fun_pow 2).div_const 2)).fun_add (hd.div_const 6)).congr_deriv
    ring
  have h' (s : ℝ) : HasDerivAt (fun x : ℝ => x^4/4-x^3/3+x^2/12) (s*(s^2-s+1/6)) s := by
    have hd := hasDerivAt_id' s
    apply ((((hd.fun_pow 4).div_const 4).fun_sub
      ((hd.fun_pow 3).div_const 3)).fun_add ((hd.fun_pow 2).div_const 12)).congr_deriv
    ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h' s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem long_piece {K τ : ℝ} (hk : 0 < K) (ht : 0 < τ)
    (h : 5/144*(τ/(2*K))^5 < τ^7/28) :
    (35/1152:ℝ)^((1:ℝ)/5)*τ^(-(2:ℝ)/5) < K := by
  have hi : 35/1152 < K^5*τ^2 := by
    field_simp at h
    linarith only [h]
  have h₁ := Real.rpow_lt_rpow (by norm_num) hi (by norm_num : (0:ℝ) < 1/5)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hk.le,
    ← Real.rpow_natCast_mul ht.le] at h₁
  norm_num at h₁
  rw [neg_div,Real.rpow_neg ht.le,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  convert h₁ using 2

end Switching.Physical
