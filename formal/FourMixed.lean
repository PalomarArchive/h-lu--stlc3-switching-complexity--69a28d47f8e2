module
public import MCSSStatementBase

public import FourDeficit
public import MixedLimit
public import PhysicalFourLaw

@[expose] public section

/-! The common endpoint conventions for Appendix A, including
budgets alternating between finite values and infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal

theorem four_budgets {T : ℝ} (ht : 0 < T) :
    minBudget field T = (minimum field T : WithTop ℕ) ∧
    IsLeast {N : ℕ | 2 ≤ N ∧ 1/T < Four.D N} (minimum field T) ∧
    ∀ N : WithTop ℕ, ballRadius field T N = ENNReal.ofReal (realRadius field T N) := by
  refine ⟨four.minBudget_eq ht,four_least ht,fun N => ballRadius_real N ?_⟩
  simp only [all,four_segments]
  exact ⟨_,Four.unrestricted_upper ht⟩

theorem four_profile (x : ℝ) : Four.profile x = radiusProfile 1 1 2 x := by
  rcases le_or_gt x 0 with hx|hx
  · rw [Four.profile_zero (hx.trans zero_le_one),radiusProfile]
    split <;> rfl
  rw [Four.profile_formula hx,profile_pos_formula hx,one_mul,div_pow,one_pow]

theorem four_mixed (n : ℝ → WithTop ℕ) (L : ℝ≥0∞)
    (hn : Tendsto (fun T => scaledBudget 1 T (n T)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun T => realRadius field T (n T)/T^5) (𝓝[>] 0) (𝓝 (limitProfile 1 1 2 L)) := by
  obtain ⟨_,hf,hi,hu⟩ := four_asymptotics
  by_cases hl : L = ∞
  · subst L
    rw [limitProfile_top]
    obtain ⟨m,hm,ht⟩ := scaled_infinite hn
    simp only [Real.rpow_one] at ht
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hi m ht) ε hε,
      Metric.tendsto_nhds.mp hu ε hε] with T hf hu
    rcases hm T with he|he
    · rw [he]; exact hf
    rw [he]
    exact hu
  obtain ⟨m,hm,ht⟩ := scaled_finite hl hn
  simp only [Real.rpow_one] at ht
  rw [limitProfile,ite_eq_right hl,← four_profile]
  apply (hf m _ ht).congr'
  filter_upwards [hm] with T he
  rw [he]
  rfl

theorem p_derivative {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt Four.Groups.P (s*(s^2+3)/(Real.sqrt (s^2+1))^3) s ∧
    1 < s*(s^2+3)/(Real.sqrt (s^2+1))^3 := by
  constructor
  · have hd := (hasDerivAt_id' s).fun_sub (Four.Groups.slope s)
    simpa only [Four.Groups.gap,sub_sub_cancel] using hd
  have hp : 0 < s := by linarith
  rw [lt_div_iff₀ (by positivity),one_mul]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,show 3*2 = 2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  linarith only [one_le_pow₀ hs (n := 2),pow_nonneg hp.le 4]

end Switching.Physical
