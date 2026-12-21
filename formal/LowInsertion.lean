module
public import MCSSStatementBase

public import LowStationary

@[expose] public section

/-! The insertion time can be fixed after choosing the time budget. The image of its abscissa covers a right interval. This gives a uniform comparison at the new abscissa without assuming a bound on any vanishing order. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a d : ℝ → ℝ} {k : ℕ} {c : ℝ}

lemma slices {E H : Type} [TopologicalSpace E] [TopologicalSpace H] [Zero E] [Zero H]
    {P : E × H → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ t in 𝓝 (0:E), ∀ᶠ x in 𝓝 (0:H), P (t,x) := by
  change ∀ᶠ z in 𝓝 ((0:E),(0:H)), P z at h
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,u,hu,h'⟩ := mem_prod_iff.mp h
  filter_upwards [hs] with t ht
  filter_upwards [hu] with x hx
  exact h' (mk_mem_prod ht hx)

lemma upper_range {P : ℝ → Prop} {g : ℝ → ℝ} (h₀ : g 0 = 0)
    (hg : AnalyticAt ℝ g 0)
    (hp : ∀ᶠ t in 𝓝[>] 0, P (g t)) (hn : ∀ᶠ t in 𝓝[>] 0, 0 < g t) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), P y := by
  have hl := lower_range (g := fun t => -g t) (P := fun y => P (-y))
    (neg_eq_zero.mpr h₀) (hg.eventually_analyticAt.mono fun _ ha => ha.continuousAt.neg)
    (by simpa using hp) (hn.mono fun _ hx => neg_neg_of_pos hx).frequently
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [pos_right,small (ht.eventually hl)] with y hy he
  simpa using he (neg_neg_of_pos hy)

lemma insert_family {i j : ι} (hi : Out (V i)) (ha : Orbit (V i) a)
    (hf : AnalyticAt ℝ (V j) 0) (hz : V j 0 = 0) (hT : 0 < T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℝ (insertFlow (V j) a t) 0 ∧
      insertFlow (V j) a t 0 = 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), Short V (T/2) 2 (insertFlow (V j) a t r) ∧
        0 < (insertFlow (V j) a t r).1 ∧ (insertFlow (V j) a t r).1 ≤ 2*r := by
  have ht : Tendsto (fun t : ℝ => (t,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [pos_right,small (gt_mem_nhds (by positivity : (0:ℝ) < T/4)),
    small (ht.eventually (flow_analytic hf).eventually_analyticAt),small (flow_still hf hz),
    small (slices (insert_horizontal hf hz ha.toFlat)),small (slices (flow_forward hf))]
    with t h₁ h₂ he hs hx hw
  refine ⟨he.comp_of_eq (f := fun r => (t,(r,a r)))
    (analyticAt_const.prod (analyticAt_id.prod ha.reg)) (by rw [ha.zero]; rfl),
    by rw [insertFlow,ha.zero]; exact hs,?_⟩
  filter_upwards [pos_right,small hx,small (ha.lim.eventually hw),
    ha.outward hi (show 0 < T/4 by positivity)] with r hr hh hb hv
  obtain ⟨s,h⟩ := hb h₁
  have h₃ := hv.add' (i := j) s (S := T/4) (h.trans_lt h₂)
  rw [show T/4+T/4 = T/2 by ring] at h₃
  exact ⟨h₃,(half_pos hr).trans_le (hh hr).1,(hh hr).2⟩

lemma Missing.stationary (h : Missing V T) (hT : 0 < T) {j l : ι}
    (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d)
    (hf : AnalyticAt ℝ (V l) 0) (hz : V l 0 = 0) :
    ∃ H > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), -H*(a u-d u) ≤ residual (V l) a u := by
  by_cases h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ residual (V l) a u
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [h₀,h.gap hT hi ha hj hd] with u hu hh
    linarith
  obtain ⟨k,c,hc,hb⟩ := negative_power (residual_reg hf ha.toFlat) h₀
  obtain ⟨C,hC,hf'⟩ := insert_fall hf hz ha.toFlat hc (hb.mono fun _ hh => hh.2)
  obtain ⟨t,ht,hfall,hq,hq₀,hw⟩ := tiny (hf'.and (insert_family hi ha hf hz hT))
  let q := insertFlow (V l) a t
  have hq' := h.above hT hj hd hq hq₀ (hw.mono fun _ hh => hh.1)
    (hw.mono fun _ hh => hh.2.1)
  let H := 3*c*2^k/(C*t)
  have hH : 0 < H := by unfold H; positivity
  have he : H*C*t = 3*c*2^k := by unfold H; field_simp
  have hgap : ∀ᶠ u in 𝓝[>] (0:ℝ), 3*c*u^k ≤ H*(a u-d u) := by
    apply upper_range (g := fun r => (q r).1) (congrArg Prod.fst hq₀)
      ((analytic_fst _).comp hq) _ (hw.mono fun _ hh => hh.2.1)
    filter_upwards [hq',hw,hfall] with r he' hwr hh
    have hh' : C*r^k*t ≤ a (q r).1-d (q r).1 := by
      change (q r).2 - a (q r).1 ≤ -(C*r^k)*t at hh
      change d (q r).1 ≤ (q r).2 at he'
      linarith
    have hxr : 0 < (q r).1 := hwr.2.1
    have hxr' : (q r).1 ≤ 2*r := hwr.2.2
    calc
      _ ≤ 3*c*(2*r)^k := by gcongr
      _ = H*(C*r^k*t) := by rw [mul_pow]; linarith only [congrArg (· * r^k) he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh' hH.le
  refine ⟨H,hH,?_⟩
  filter_upwards [hgap,hb] with u hu hh
  linarith only [hu,hh.1]

end Switching.Low

