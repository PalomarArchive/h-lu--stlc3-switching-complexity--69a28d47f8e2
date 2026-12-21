module
public import MCSSStatementBase

public import LowGerm

@[expose] public section

/-! If a three-piece lower half-axis interval is missing, all short analytic two-piece families stay above every incoming graph on the corresponding side. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

def Missing (V : Fields ι Plane) (T : ℝ) : Prop :=
  ¬ ∀ᶠ y in 𝓝 (0:ℝ), y < 0 → Short V T 3 (0,y)

lemma Missing.flip_x (h : Missing V T) : Missing (push flipX V) T := by
  intro hc
  exact h (hc.mono fun y hy hn => by
    have hh := (hy hn).unpush
    simpa using hh)

lemma Missing.axis (h : Missing V T) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (h₀ : g 0 = 0) (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), Short V T 3 (0,g r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ g r := by
  by_contra hn
  have hn' : ∃ᶠ r in 𝓝[>] (0:ℝ), g r < 0 := by simpa using not_eventually.mp hn
  exact h (lower_range (P := fun y => Short V T 3 (0,y)) h₀
    (hg.eventually_analyticAt.mono fun _ ht => ht.continuousAt) hh hn')

lemma Rect.to_axis (B : Rect (V i)) (hT : 0 < T) : ∀ᶠ q in 𝓝 (0:Plane),
    q.1 * (V i 0).1 ≤ 0 → Short V (T/2) 2 q → Short V T 3 (0,B.height q) := by
  filter_upwards [B.backward (half_pos hT),snd_lim.eventually B.axis] with q hb he hn hw
  rcases hn.eq_or_lt with h|h
  · have hx := (mul_eq_zero.mp h).resolve_right B.along.1
    have hz : (0,B.height q) = q := by
      have hq : ((0,q.2):Plane) = q := Prod.ext hx.symm rfl
      rw [hq] at he
      exact Prod.ext hx.symm (show (B.coord q).2 = q.2 from congrArg Prod.snd he)
    rw [hz]
    exact hw.mono (by linarith) (by decide)
  obtain ⟨s,hs⟩ := hb h
  simpa only [add_halves] using hw.add' s hs

lemma Missing.projection (h : Missing V T) (hT : 0 < T) (B : Rect (V i))
    {q : ℝ → Plane} (hq : AnalyticAt ℝ q 0) (h₀ : q 0 = 0)
    (hw : ∀ᶠ r in 𝓝[>] (0:ℝ), Short V (T/2) 2 (q r))
    (hx : ∀ᶠ r in 𝓝[>] (0:ℝ), (q r).1 * (V i 0).1 ≤ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ B.height (q r) := by
  apply h.axis (B.height_reg.comp_of_eq hq h₀) (by simp [h₀,B.height_zero])
  filter_upwards [small ((lim_zero hq.continuousAt h₀).eventually (B.to_axis hT)),hw,hx]
    with r he hr hx'
  exact he hx' hr

lemma Missing.above (h : Missing V T) (hT : 0 < T) {d : ℝ → ℝ}
    (hi : Inward (V i)) (hd : Orbit (V i) d)
    {q : ℝ → Plane} (hq : AnalyticAt ℝ q 0) (h₀ : q 0 = 0)
    (hw : ∀ᶠ r in 𝓝[>] (0:ℝ), Short V (T/2) 2 (q r))
    (hx : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < (q r).1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), d (q r).1 ≤ (q r).2 := by
  obtain ⟨B,hB⟩ := hd.returns
  have hp := h.projection hT B hq h₀ hw (hx.mono fun _ he =>
    (mul_neg_of_pos_of_neg he hi.1).le)
  filter_upwards [hp,small ((lim_zero hq.continuousAt h₀).eventually hB)] with r he hr
  exact le_of_not_gt fun hh => he.not_gt (hr.1.mpr hh)

lemma trace_short (hV : Regular V) (hT : 0 < T) (i : ι) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Short V T 1 (trace (V i) r) := by
  have ht : Tendsto (fun t : ℝ => (t,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [pos_right,small (gt_mem_nhds hT),small
    (ht.eventually (flow_forward (hV i)))] with t hp he ha
  obtain ⟨s,hs⟩ := ha hp
  exact ⟨single s,le_rfl,(single_time (V := V) (i := i) s).trans_lt (hs.trans_lt he)⟩

lemma Missing.nonneg (h : Missing V T) (hT : 0 < T) (hV : Regular V)
    (hv : Axis V) (i : ι) : 0 ≤ (V i 0).2 := by
  by_contra! hn
  have hx := (analytic_fst _).comp (trace_reg (hV i))
  obtain ⟨⟨j,hj⟩,l,hl⟩ := hv
  have he : ∃ k, Along (V k) ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (trace (V i) r).1 * (V k 0).1 ≤ 0 := by
    rcases germ_sign hx with h₁|h₁
    · exact ⟨l,hl.along,h₁.mono fun _ hg => mul_nonpos_of_nonneg_of_nonpos hg hl.1.le⟩
    · exact ⟨j,hj.along,h₁.mono fun _ hg => (mul_neg_of_neg_of_pos hg hj.1).le⟩
  obtain ⟨k,hk,hh⟩ := he
  obtain ⟨B⟩ := rect_exists (hV k) hk
  have hw := h.projection hT B (trace_reg (hV i)) (trace_zero (hV i))
    ((trace_short hV (half_pos hT) i).mono fun _ ht => ht.mono le_rfl (by decide)) hh
  have hd : HasDerivAt (fun t => B.height (trace (V i) t)) (V i 0).2 0 :=
    B.height_deriv.comp_hasDerivAt_of_eq _ (flow_initial (hV i)) (flow_zero (hV i)).symm
  have hg := neg_right hd (by rw [trace_zero (hV i),B.height_zero]) hn
  obtain ⟨_,hp,hq⟩ := (hw.and hg).exists
  exact hq.not_ge hp

lemma Missing.gap (h : Missing V T) (hT : 0 < T) {j : ι} {a d : ℝ → ℝ}
    (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), d x ≤ a x :=
  h.above hT hj hd (q := fun x => (x,a x)) (analyticAt_id.prod ha.reg)
    (Prod.ext rfl ha.zero) ((ha.outward hi (half_pos hT)).mono fun _ hh =>
      hh.mono le_rfl (by decide)) pos_right

end Switching.Low

