module
public import MCSSStatementBase

public import LowGerm

@[expose] public section

/-! Comparison of the first nonzero coefficients of analytic germs on the positive half-axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


lemma leading_limit (hb : AnalyticAt ℝ b 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), g x = x^k * b x) :
    Tendsto (fun x => g x/x^k) (𝓝[>] 0) (𝓝 (b 0)) := by
  apply (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [pos_right,small he] with x hx hh
  rw [hh,mul_div_cancel_left₀ _ (pow_pos hx _).ne']

lemma positive_lead (hg : AnalyticAt ℝ g 0) (hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ g x)
    (h₀ : ¬∀ᶠ x in 𝓝 (0:ℝ), g x = 0) :
    ∃ n : ℕ, ∃ A > (0:ℝ), Tendsto (fun x => g x/x^n) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨n,b,hb,h₁,he⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h₀
  simp only [sub_zero,smul_eq_mul] at he
  have hl := leading_limit hb he
  have hh : 0 ≤ b 0 := by
    apply ge_of_tendsto hl
    filter_upwards [pos_right,hn] with x hx hv
    exact div_nonneg hv (pow_pos hx _).le
  exact ⟨n,b 0,hh.lt_of_ne h₁.symm,hl⟩

lemma compare_orders (hA : 0 < A) (hB : 0 < B) (hk : n ≤ k)
    (hg : Tendsto (fun u => g u/u^n) (𝓝[>] 0) (𝓝 A))
    (hb : Tendsto (fun u => b u/u^k) (𝓝[>] 0) (𝓝 (-B))) :
    ∃ H > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), -H*g u ≤ b u := by
  let H := 2*B/(A/2)
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H,hH,?_⟩
  filter_upwards [pos_right,small (gt_mem_nhds zero_lt_one),
    hg.eventually_const_lt (half_lt_self hA),hb.eventually_const_lt (show -2*B < -B by linarith)]
    with x hx h₁ hh h₂
  have h₃ := (lt_div_iff₀ (pow_pos hx n)).mp hh
  have h₄ := (lt_div_iff₀ (pow_pos hx k)).mp h₂
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le h₁.le hk) (mul_pos zero_lt_two hB).le
  have h₆ := mul_lt_mul_of_pos_left h₃ hH
  rw [← mul_assoc,show H*(A/2)=2*B by unfold H; field_simp] at h₆
  linarith only [h₄,h₅,h₆]

end Switching.Low

