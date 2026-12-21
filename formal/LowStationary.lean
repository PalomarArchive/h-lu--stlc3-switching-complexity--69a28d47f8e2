module
public import MCSSStatementBase

public import LowRate

@[expose] public section

/-! An insertion at a stationary field. All small initial abscissae and insertion times are covered by the same estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a d : ℝ → ℝ} {k : ℕ} {c : ℝ}

def insertFlow (f : Plane → Plane) (a : ℝ → ℝ) (t r : ℝ) := flow f (t,(r,a r))

lemma insert_lim (hf : AnalyticAt ℝ f 0) (ha : Flat a) :
    Tendsto (fun p : Plane => insertFlow f a p.1 p.2) (𝓝 0) (𝓝 0) :=
  (flow_lim hf).comp (fst_lim.prodMk_nhds (ha.lim.comp snd_lim))

lemma insert_horizontal (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) :
    ∀ᶠ p in 𝓝 (0:Plane), 0 < p.2 →
      p.2 / 2 ≤ (insertFlow f a p.1 p.2).1 ∧ (insertFlow f a p.1 p.2).1 ≤ 2*p.2 := by
  have h₁ : Tendsto (fun p : Plane => (p.1,(p.2,a p.2))) (𝓝 0) (𝓝 0) :=
    fst_lim.prodMk_nhds (ha.lim.comp snd_lim)
  have h₂ : Tendsto (fun p : Plane => (p.1,(0:Plane))) (𝓝 0) (𝓝 0) :=
    fst_lim.prodMk_nhds tendsto_const_nhds
  have he := (flow_analytic hf).hasStrictFDerivAt.isLittleO.def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [(h₁.prodMk_nhds h₂).eventually he, fst_lim.eventually (flow_still hf hz),
    snd_lim.eventually ha.value_small] with p hp hs hb hr
  change flow f (p.1,0) = 0 at hs
  change |a p.2| ≤ |p.2| at hb
  rw [abs_of_pos hr] at hb
  simp only [hs,sub_zero,flow_tangent hf,hz,smul_zero,zero_add,Prod.fst_sub,Prod.snd_sub,
    sub_self,Prod.norm_def,Real.norm_eq_abs,abs_zero, max_eq_left hb,abs_of_pos hr,
    max_eq_right hr.le,max_le_iff] at hp
  change p.2/2 ≤ (flow f (p.1,(p.2,a p.2))).1 ∧ (flow f (p.1,(p.2,a p.2))).1 ≤ 2*p.2
  constructor <;> linarith only [hr,(abs_le.mp hp.1).1,(abs_le.mp hp.1).2]

def defect (a : ℝ → ℝ) (q : Plane) : ℝ := q.2 - a q.1
def defectRate (f : Plane → Plane) (a : ℝ → ℝ) (q : Plane) : ℝ :=
  rate f q.1 q.2 (deriv a q.1)

lemma defect_deriv (hf : AnalyticAt ℝ f 0) (ha : Flat a) :
    ∀ᶠ p in 𝓝 (0:Plane),
      HasDerivAt (fun t => defect a (insertFlow f a t p.2))
        (defectRate f a (insertFlow f a p.1 p.2)) p.1 := by
  have h₁ : Tendsto (fun p : Plane => (p.1,(p.2,a p.2))) (𝓝 0) (𝓝 0) :=
    fst_lim.prodMk_nhds (ha.lim.comp snd_lim)
  filter_upwards [h₁.eventually (flow_deriv hf),
    (fst_lim.comp (insert_lim hf ha)).eventually ha.reg.eventually_analyticAt] with p hd he
  let q := fun t => insertFlow f a t p.2
  have hq : HasDerivAt q (f (q p.1)) p.1 := hd
  have hx : HasDerivAt (fun t => (q t).1) (f (q p.1)).1 p.1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hq
  have hy : HasDerivAt (fun t => (q t).2) (f (q p.1)).2 p.1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hq
  change AnalyticAt ℝ a (q p.1).1 at he
  have hh := hy.sub (he.differentiableAt.hasDerivAt.comp_of_eq p.1 hx rfl)
  rw [mul_comm] at hh
  exact hh

lemma defect_control (hf : AnalyticAt ℝ f 0) (ha : Flat a) :
    ∃ K > (0:ℝ), ∀ᶠ q in 𝓝 (0:Plane),
      |defectRate f a q - residual f a q.1| ≤ K * |defect a q| := by
  obtain ⟨K,hK,r,hr,hl⟩ := rate_lip hf
  refine ⟨K,hK,?_⟩
  filter_upwards [fst_lim.eventually ha.slope_small,fst_lim.eventually ha.value_small,
    closedBall_mem_nhds (0:Plane) hr] with q hp hb hq
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hq
  exact hl _ _ _ _ hq.1 hq.2 (le_trans hb hq.1) hp

lemma negative_power {s : ℝ → ℝ} (hs : AnalyticAt ℝ s 0)
    (hn : ¬∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ s u) :
    ∃ k : ℕ, ∃ c > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), -3*c*u^k ≤ s u ∧ s u ≤ -c*u^k := by
  obtain ⟨k,b,hb,h₀,he⟩ := negative_lead hs hn
  let c := -b 0/2
  have hc : 0 < c := by unfold c; linarith
  have h₁ : -3*c < b 0 := by unfold c; linarith
  have h₂ : b 0 < -c := by unfold c; linarith
  refine ⟨k,c,hc,?_⟩
  filter_upwards [small he,pos_right,small (hb.continuousAt.eventually
    (Ioo_mem_nhds h₁ h₂))] with u hu hp hv
  rw [hu,mul_comm (u^k)]
  exact ⟨mul_le_mul_of_nonneg_right hv.1.le (pow_pos hp _).le,
    mul_le_mul_of_nonneg_right hv.2.le (pow_pos hp _).le⟩

lemma insert_fall (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hc : 0 < c) (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), residual f a u ≤ -c*u^k) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      defect a (insertFlow f a t r) ≤ -(C*r^k)*t := by
  obtain ⟨K,hK,hl⟩ := defect_control hf ha
  let C := c/(2*2^k)
  have hC : 0 < C := by unfold C; positivity
  have hu : ∀ᶠ p in 𝓝 (0:Plane), 0 < p.2 →
      defectRate f a (insertFlow f a p.1 p.2) ≤
        -2 * (C*p.2^k) + K * |defect a (insertFlow f a p.1 p.2)| := by
    filter_upwards [insert_horizontal hf hz ha,(insert_lim hf ha).eventually hl,
      (fst_lim.comp (insert_lim hf ha)).eventually
        (eventually_nhdsWithin_iff.mp hs)] with p hv he hh hp
    let u := (insertFlow f a p.1 p.2).1
    have hx : p.2/2 ≤ u := (hv hp).1
    have hn : residual f a u ≤ -c*u^k := hh ((half_pos hp).trans_le hx)
    have hpow : c*(p.2/2)^k ≤ c*u^k := by gcongr
    have hid : c*(p.2/2)^k = 2*(C*p.2^k) := by
      unfold C
      rw [div_pow]
      field_simp
    change |defectRate f a _ - residual f a u| ≤ K*|defect a _| at he
    linarith only [hn,hid,hpow,(abs_le.mp he).2]
  obtain ⟨δ,hδ,hp⟩ := box (hu.and (defect_deriv hf ha))
  have hm : ∀ᶠ r in 𝓝 (0:ℝ), defect a (insertFlow f a 0 r) = 0 := by
    filter_upwards [ha.lim.eventually (flow_start hf)] with r he
    simp only [insertFlow,he,defect,sub_self]
  have hkt : ∀ᶠ t in 𝓝 (0:ℝ), K*t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
  refine ⟨C,hC,?_⟩
  filter_upwards [pos_right,small (gt_mem_nhds hδ),small hkt] with t ht ht' hk
  filter_upwards [pos_right,small (gt_mem_nhds hδ),small hm] with r hr hr' he
  have hb (s : ℝ) (hh : s ∈ Icc 0 t) : |s| ≤ δ := by
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans ht'.le
  have hrr : ‖r‖ ≤ δ := by rw [Real.norm_of_nonneg hr.le]; exact hr'.le
  exact scalar_fall (w := fun s => defect a (insertFlow f a s r))
    (d := fun s => defectRate f a (insertFlow f a s r)) ht hK.le hk
    (mul_nonneg hC.le (pow_pos hr _).le)
    (fun s hh => (hp s r (hb s hh) hrr).2) he
    (fun s hh => (hp s r (hb s (Ioo_subset_Icc_self hh)) hrr).1 hr)

end Switching.Low

