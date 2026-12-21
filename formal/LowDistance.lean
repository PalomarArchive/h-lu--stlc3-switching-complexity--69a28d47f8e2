module
public import MCSSStatementBase

public import LowAverage

@[expose] public section

/-! Uniform abscissa estimate during the inserted stationary flow in Appendix C. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


theorem insert_reg (hf : AnalyticAt ℝ f 0) (ha : Flat a) :
    AnalyticAt ℝ (fun p : Plane => insertFlow f a p.1 p.2) 0 := by
  have ht := analytic_fst (0:Plane)
  have hr := analytic_snd (0:Plane)
  exact (flow_analytic hf).comp_of_eq (ht.prod (hr.prod (ha.reg.comp_of_eq hr rfl)))
    (by simp [ha.zero])

lemma relative_speed (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : Plane in 𝓝 0,
      |(f (insertFlow f a p.1 p.2)).1| ≤ C * |p.2| := by
  have h₀ : insertFlow f a 0 0 = 0 := by
    rw [insertFlow,ha.zero]; exact flow_zero hf
  have h := hf.comp_of_eq (insert_reg hf ha) h₀
  obtain ⟨C,U,hU,hC⟩ := (h.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun p : Plane => (p.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    fst_lim.prodMk_nhds tendsto_const_nhds
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hU,ht.eventually hU,fst_lim.eventually (flow_still hf hz)] with p hp hp' hs
  have he := hC.norm_sub_le hp hp'
  have hs' : insertFlow f a p.1 0 = 0 := by rw [insertFlow,ha.zero]; exact hs
  simp only [Function.comp_apply,hs',hz,sub_zero,Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,
    Prod.snd_sub,sub_self,abs_zero,max_eq_right (abs_nonneg p.2),max_le_iff] at he
  exact he.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

theorem horizontal_rate (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : Plane in 𝓝 0, 0 ≤ p.1 → 0 < p.2 →
      |(insertFlow f a p.1 p.2).1/p.2-1| ≤ C*p.1 := by
  obtain ⟨C,hC,h⟩ := relative_speed hf hz ha
  have ht : Tendsto (fun p : Plane => (p.1,(p.2,a p.2))) (𝓝 0) (𝓝 0) :=
    fst_lim.prodMk_nhds (ha.lim.comp snd_lim)
  obtain ⟨δ,hd,he⟩ := box (h.and (ht.eventually (flow_deriv hf)))
  refine ⟨C,hC,?_⟩
  filter_upwards [closedBall_mem_nhds (0:Plane) hd,
    snd_lim.eventually (ha.lim.eventually (flow_start hf))] with p hp hp₀ ht₀ hr
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hp
  let u := fun t => (insertFlow f a t p.2).1
  let b := fun t => (f (insertFlow f a t p.2)).1
  have ha' (s) (hs : s ∈ Icc 0 p.1) : |b s| ≤ C*p.2 ∧ HasDerivAt u (b s) s := by
    have hs' : |s| ≤ δ := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans (by simpa [Real.norm_of_nonneg ht₀] using hp.1)
    obtain ⟨h₁,h₂⟩ := he s p.2 hs' hp.2
    rw [abs_of_pos hr] at h₁
    exact ⟨h₁,(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
      (show HasDerivAt (fun t => insertFlow f a t p.2) (f (insertFlow f a s p.2)) s from h₂)⟩
  have h₀ : u 0 = p.2 := by change (flow f (0,(p.2,a p.2))).1 = p.2; rw [hp₀]
  change |u p.1/p.2-1| ≤ C*p.1
  rw [div_sub_one hr.ne',abs_div,abs_of_pos hr,div_le_iff₀ hr,← h₀]
  rcases ht₀.eq_or_lt with h'|h'
  · rw [← h']; simp
  obtain ⟨s,hs,hs'⟩ := mvt h' (fun t ht => (ha' _ ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (ha' _ (Ioo_subset_Icc_self ht)).2)
  rw [hs',sub_zero,abs_mul,abs_of_pos h',h₀]
  linarith only [mul_le_mul_of_nonneg_right (ha' _ (Ioo_subset_Icc_self hs)).1 ht₀]

end Switching.Low

