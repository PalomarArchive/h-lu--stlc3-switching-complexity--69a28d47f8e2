module
public import MCSSStatementBase

public import LowShort

@[expose] public section

/-! A strict supporting form on the nonzero initial velocities contradicts STLC. The displacement is estimated using only the durations weighted by the initial speeds. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b : E} {f : E → E} {i : ι} {t T S : ℝ} {k m : ℕ}

lemma mvt {f d : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hc : ContinuousOn f (Icc l r)) (hf : ∀ t ∈ Ioo l r, HasDerivAt f (d t) t) :
    ∃ t ∈ Ioo l r, f r - f l = d t * (r-l) := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d hlr hc hf
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hlr).ne').mp h).symm⟩

def Trip.weight : {a b : E} → Trip V a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons i s w => ‖V i 0‖ * s.h + w.weight

theorem Trip.weight_nonneg (w : Trip V a b) : 0 ≤ w.weight := by
  induction w with
  | nil => exact le_rfl
  | cons _ s _ ih => exact add_nonneg (mul_nonneg (norm_nonneg _) s.pos.le) ih

theorem Trip.deviation (w : Trip V a b) (L : E →L[ℝ] ℝ) {D c : ℝ} (hD : 0 ≤ D)
    (h : w.On fun x => ∀ i, ‖V i x‖ ≤ ‖V i 0‖ + D ∧ c * ‖V i 0‖ - D ≤ L (V i x)) :
    w.On (fun x => ‖x‖ ≤ ‖a‖ + w.weight + D*w.time) ∧
    c * w.weight - D*w.time ≤ L b - L a := by
  induction w with
  | nil => simp [On,weight,time]
  | @cons x y z i s w ih =>
    obtain ⟨h₁,h₂⟩ := ih h.2
    have hm (t : ℝ) (ht : t ∈ Icc 0 s.h) : ‖s.g t‖ ≤ ‖x‖ + (‖V i 0‖ + D)*s.h := by
      have hb := s.move ht (M := ‖V i 0‖+D)
        (fun u hu => (h.1 u (Icc_subset_Icc_right ht.2 hu) i).1)
      linarith only [hb, norm_le_norm_sub_add (s.g t) x,
        mul_le_mul_of_nonneg_left ht.2 (add_nonneg (norm_nonneg (V i 0)) hD)]
    have hy := hm _ (right_mem_Icc.mpr s.pos.le)
    rw [s.finish] at hy
    have hd (u : ℝ) (hu : u ∈ Ioo 0 s.h) :
        HasDerivAt (L ∘ s.g) (L (V i (s.g u))) u :=
      L.hasFDerivAt.comp_hasDerivAt _ (s.deriv hu)
    obtain ⟨u,hu,he⟩ := mvt s.pos (L.continuous.comp_continuousOn s.cont) hd
    simp only [Function.comp_apply,s.start,s.finish,sub_zero] at he
    rw [weight,time,On]
    refine ⟨⟨fun t ht => ?_,h₁.mono fun a ha => ?_⟩,?_⟩
    · linarith only [hm t ht,w.weight_nonneg,mul_nonneg hD w.nonneg]
    · linarith only [ha,hy]
    · linarith only [he,h₂,mul_le_mul_of_nonneg_right
        (h.1 u (Ioo_subset_Icc_self hu) i).2 s.pos.le]

lemma local_lip {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {g : E → H} (hg : AnalyticAt ℝ g 0) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ x in 𝓝 (0:E), ‖g x - g 0‖ ≤ C*‖x‖ := by
  obtain ⟨K,U,hU,hK⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  filter_upwards [eventually_ge_atTop (K:ℝ)] with C hC
  filter_upwards [hU] with x hx
  simpa only [sub_zero] using (hK.norm_sub_le hx (mem_of_mem_nhds hU)).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

lemma Trip.On.and {P Q : E → Prop} {w : Trip V a b} (hp : w.On P) (hq : w.On Q) :
    w.On (fun x => P x ∧ Q x) := by
  induction w with
  | nil => exact ⟨hp,hq⟩
  | cons _ _ _ ih => exact ⟨fun u hu => ⟨hp.1 u hu,hq.1 u hu⟩,ih hp.2 hq.2⟩

variable [Finite ι] [CompleteSpace E]

lemma Regular.speeds (hV : Regular V) (L : E →L[ℝ] ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 0, ∀ i, ‖V i x - V i 0‖ ≤ K*‖x‖ ∧
      ‖L (V i x) - L (V i 0)‖ ≤ K*‖x‖ := by
  apply bound_eventually
  simp only [eventually_all,eventually_and]
  exact fun i => ⟨local_lip (hV i),local_lip ((L.analyticAt _).comp (hV i))⟩

omit [CompleteSpace E] in
lemma strict_margin (L : E →L[ℝ] ℝ) (h : ∀ i, V i 0 ≠ 0 → 0 < L (V i 0)) :
    ∃ c > (0:ℝ), ∀ i, c*‖V i 0‖ ≤ L (V i 0) := by
  apply tiny
  rw [eventually_all]
  intro i
  by_cases hi : V i 0 = 0
  · simp [hi]
  apply small
  exact ((continuous_id.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds (by simpa using h i hi))).mono fun _ hh => le_of_lt hh

theorem STLC.not_pointed (h : STLC V) (hV : Regular V) (L : E →L[ℝ] ℝ) (hn : L ≠ 0)
    (hp : ∀ i, V i 0 ≠ 0 → 0 < L (V i 0)) : False := by
  obtain ⟨c,hc,hm⟩ := strict_margin L hp
  obtain ⟨K,hK,hb⟩ := hV.speeds L
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), (1+c)*K*t < c :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hc))
  obtain ⟨T,hT,h₀,h₁⟩ := tiny ((hV.locality hb).and (small ht))
  have hn' : ∃ x, L x < 0 := by
    by_contra! he
    exact hn (ContinuousLinearMap.ext fun x => le_antisymm
      (by simpa using he (-x)) (he _))
  obtain ⟨x,hx⟩ := hn'
  have hx' : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0
  obtain ⟨r,hr,w,_,hw⟩ := tiny (small (hx'.eventually
    (mem_interior_iff_mem_nhds.mp (h T hT))))
  obtain ⟨R,hR,hmax,least⟩ := w.max
  have hdev : w.On fun x => ∀ i, ‖V i x‖ ≤ ‖V i 0‖ + K*R ∧
      c * ‖V i 0‖ - K*R ≤ L (V i x) := by
    have hf := h₀ _ w hw
    apply (hf.and hmax).mono
    rintro x ⟨hh,hr'⟩ i
    obtain ⟨ha,hb'⟩ := hh i
    rw [Real.norm_eq_abs] at hb'
    constructor
    · linarith only [ha,norm_le_norm_sub_add (V i x) (V i 0),mul_le_mul_of_nonneg_left hr' hK.le]
    · linarith only [hm i,(abs_le.mp hb').1,mul_le_mul_of_nonneg_left hr' hK.le]
  obtain ⟨hb',hl⟩ := w.deviation L (mul_nonneg hK.le hR) hdev
  have h₂ := least _ hb'
  simp only [map_zero,norm_zero,zero_add,sub_zero,map_smul,smul_eq_mul] at hl h₂
  have h₃ := (mul_lt_mul_of_pos_left hw (mul_pos (add_pos zero_lt_one hc) hK)).trans h₁
  linarith only [mul_le_mul_of_nonneg_left h₂ hc.le,
    mul_le_mul_of_nonneg_right h₃.le hR,hl,mul_neg_of_pos_of_neg hr hx]

end Switching.Low

