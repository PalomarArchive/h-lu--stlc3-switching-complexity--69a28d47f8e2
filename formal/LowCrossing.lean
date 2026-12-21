module
public import MCSSStatementBase

public import LowAsymptotic

@[expose] public section

/-! The two vanishing times of Appendix C. Compare the gap with the incoming graph at the new horizontal coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


lemma monomial_time (hc : 0 < c) (hn : 0 < n) :
    AnalyticAt ℝ (fun x : ℝ => c*x^n) 0 ∧ (c*(0:ℝ)^n = 0) ∧
    Tendsto (fun x : ℝ => c*x^n) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : AnalyticAt ℝ (fun x : ℝ => c*x^n) 0 := analyticAt_const.mul (analyticAt_id.pow n)
  have he : c*(0:ℝ)^n = 0 := by rw [zero_pow hn.ne',mul_zero]
  exact ⟨h,he,tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [he] using (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)),
      pos_right.mono fun _ hr => mul_pos hc (pow_pos hr n)⟩⟩

theorem crossing_limit (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hk : k < n) (hc : 0 < c)
    (hb : Tendsto (fun u => residual f a u/u^k) (𝓝[>] 0) (𝓝 (-B)))
    (hd : Tendsto (fun u => (a u-d u)/u^n) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun r => defect d (insertFlow f a (c*r^(n-k)) r)/r^n)
      (𝓝[>] 0) (𝓝 (A-c*B)) := by
  have hs := (monomial_time hc (Nat.sub_pos_of_lt hk)).2.2
  have h₀ := inserted_height hf hz ha hs hb
  have h₁ := (moved_power hf hz ha (g := fun u => a u-d u) hd).comp (paired_time hs)
  have h₂ := h₁.add (h₀.const_mul c)
  rw [mul_neg,← sub_eq_add_neg] at h₂
  apply h₂.congr'
  filter_upwards [pos_right] with r hr
  simp only [Function.comp_apply]
  rw [mul_assoc c (r^(n-k)),← pow_add,Nat.sub_add_cancel hk.le]
  unfold defect
  field_simp
  ring

theorem insert_below (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hk : k < n) (hc : 0 < c) (hc' : A < c*B)
    (hb : Tendsto (fun u => residual f a u/u^k) (𝓝[>] 0) (𝓝 (-B)))
    (hd : Tendsto (fun u => (a u-d u)/u^n) (𝓝[>] 0) (𝓝 A)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), let q := insertFlow f a (c*r^(n-k)) r; q.2 < d q.1 := by
  have h := crossing_limit hf hz ha hk hc hb hd
  filter_upwards [pos_right,h.eventually (gt_mem_nhds (sub_neg.mpr hc'))] with r hr hh
  apply sub_neg.mp
  simpa [defect] using (div_lt_iff₀ (pow_pos hr n)).mp (show defect d (insertFlow f a (c*r^(n-k)) r)/r^n < 0 from hh)

theorem insert_coincident (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hB : 0 < B) (hb : Tendsto (fun u => residual f a u/u^k) (𝓝[>] 0) (𝓝 (-B)))
    (hd : ∀ᶠ u in 𝓝 0, a u = d u) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), let q := insertFlow f a r r; q.2 < d q.1 := by
  have he : Tendsto (fun u => (a u-d u)/u^(k+1)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [small hd] with u hu
    simp [hu]
  simpa only [show k.succ-k=1 by omega,pow_one,one_mul] using
    (insert_below hf hz ha (Nat.lt_succ_self k) zero_lt_one (by simpa using hB : 0 < 1*B) hb he)

end Switching.Low

