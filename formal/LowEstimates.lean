module
public import MCSSStatementBase

public import LowTests
public import LowCone

@[expose] public section

/-! Lengths of the short excursions. The transverse correction has time O(|u|) and changes height by O(r²) on each analytic first leg. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}

lemma analytic_multiple (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = deriv a 0 ∧ ∀ᶠ r in 𝓝 0, a r = r*b r := by
  obtain ⟨b,hb,he⟩ := AnalyticDivision.factor (e := (1:ℝ)) (g := id)
    (L := (0:ℝ →L[ℝ] ℝ)) ha (by simp) (by simp) (by simp)
  have he' : a =ᶠ[𝓝 (0:ℝ)] fun r => r*b r := by simpa [Filter.EventuallyEq,h₀] using he
  have hd : HasDerivAt a (b 0) 0 := by
    have hh := (hasDerivAt_id' (0:ℝ)).mul hb.differentiableAt.hasDerivAt
    simp only [one_mul,zero_mul,add_zero] at hh
    exact hh.congr_of_eventuallyEq he'
  exact ⟨b,hb,hd.deriv.symm,he'⟩

lemma analytic_linear (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0) :
    ∃ C > (0:ℝ), ∀ᶠ r in 𝓝 0, |a r| ≤ C*|r| := by
  obtain ⟨b,hb,_,he⟩ := analytic_multiple ha h₀
  refine ⟨|b 0|+1,by positivity,?_⟩
  filter_upwards [he,hb.continuousAt.abs.eventually
    (gt_mem_nhds (lt_add_one |b 0|))] with r hr hb'
  rw [hr,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hb'.le (abs_nonneg _)

lemma Flat.quadratic (ha : Flat a) :
    ∃ C > (0:ℝ), ∀ᶠ r in 𝓝 0, |a r| ≤ C*r^2 := by
  obtain ⟨b,hb,hb',he⟩ := analytic_multiple ha.reg ha.zero
  obtain ⟨C,hC,h⟩ := analytic_linear hb (hb'.trans ha.slope)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,h] with r hr hl
  rw [hr,abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_eq
    (by rw [mul_assoc,← sq,sq_abs])

theorem Rect.time_bound (R : Rect f) :
    ∀ᶠ p in 𝓝 (0:Plane), |R.time p| ≤ (3/2/|(f 0).1|)*|p.1| := by
  have ht : Tendsto (fun q : Plane => (q,((0:ℝ),q.2))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (axis_lim.comp snd_lim)
  filter_upwards [ht.eventually R.diff,snd_lim.eventually R.axis] with q hd he
  simp [he,Prod.norm_def] at hd
  rw [time,abs_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  linarith only [hd.1,abs_sub_abs_le_abs_sub (R.coord q).1 q.1]

theorem Rect.correction {q : ℝ → Plane} (R : Rect f)
    (hq : AnalyticAt ℝ q 0) (h₀ : q 0 = 0) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ᶠ r in 𝓝 0,
      |R.time (q r)| ≤ D*|r| ∧ |R.height (q r) - (q r).2| ≤ K*r^2 := by
  have ht := R.time_reg.comp_of_eq hq h₀
  obtain ⟨D,hD,hd⟩ := analytic_linear ht (by simp [h₀,R.time_zero])
  have he : Flat (fun r => R.height (q r) - (q r).2) := by
    refine ⟨(R.height_reg.comp_of_eq hq h₀).sub ((analytic_snd _).comp hq),
      by simp [h₀,R.height_zero],?_⟩
    have h := hq.differentiableAt.hasDerivAt
    have hh := R.height_deriv.comp_hasDerivAt_of_eq _ h h₀.symm
    have hp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h
    exact (hh.sub hp).deriv.trans (sub_self _)
  obtain ⟨K,hK,hk⟩ := he.quadratic
  exact ⟨D,K,hD,hK,hd.and hk⟩

theorem Parametric.length_bound {q : ℝ → Plane} (h : Parametric V q k) :
    ∃ w : List (ι × (ℝ → ℝ)), w ≠ [] ∧ w.length ≤ k ∧
      ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
        Path V (atParameter w r) 0 (q r) ∧ 0 < Physical.duration (atParameter w r) ∧
        Physical.duration (atParameter w r) ≤ C*r := by
  obtain ⟨w,hn,hl,ha,_,hh⟩ := h.positive
  obtain ⟨hf,h₀⟩ := family_time w ha
  obtain ⟨C,hC,hc⟩ := analytic_linear hf h₀
  refine ⟨w,hn,hl,C,hC,?_⟩
  filter_upwards [pos_right,hh,small hc] with r hr hp he
  exact ⟨hp.1,hp.2.2,by simpa [abs_of_pos hr,abs_of_pos hp.2.2] using he⟩

end Switching.Low

