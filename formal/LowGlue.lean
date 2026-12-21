module
public import MCSSStatementBase

public import LowMoving

@[expose] public section

/-! The two moving graphs meet with zero slope. Reflecting the abscissa reverses the slope and the horizontal component of the field together. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a b d : ℝ → ℝ}

def glue (a b : ℝ → ℝ) (x : ℝ) := if 0 ≤ x then a x else b (-x)

structure Smooth (a : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  slope : deriv a 0 = 0
  c1 : ContDiffAt ℝ 1 a 0
  nearby : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ a x ∧ |a x| ≤ |x| ∧ |deriv a x| ≤ 1

lemma glue_pos (ha : Flat a) (b : ℝ → ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), glue a b x = a x ∧ deriv (glue a b) x = deriv a x ∧
      DifferentiableAt ℝ (glue a b) x := by
  filter_upwards [pos_right,small ha.reg.eventually_analyticAt] with x hx he
  have h : glue a b =ᶠ[𝓝 x] a :=
    (eventually_gt_nhds hx).mono fun _ ht => ite_eq_left ht.le
  exact ⟨h.self_of_nhds,h.deriv_eq,he.differentiableAt.congr_of_eventuallyEq h⟩

lemma glue_neg (hb : Flat b) (a : ℝ → ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), glue a b (-x) = b x ∧ deriv (glue a b) (-x) = -deriv b x ∧
      DifferentiableAt ℝ (glue a b) (-x) := by
  filter_upwards [pos_right,small hb.reg.eventually_analyticAt] with x hx he
  have h : glue a b =ᶠ[𝓝 (-x)] fun y => b (-y) :=
    (eventually_lt_nhds (neg_neg_of_pos hx)).mono fun _ ht => ite_eq_right ht.not_ge
  have hd := he.differentiableAt.hasDerivAt.comp_of_eq (-x)
    (hasDerivAt_id' (-x)).fun_neg (neg_neg x).symm
  rw [mul_neg_one] at hd
  have hs : HasDerivAt (glue a b) (-deriv b x) (-x) := hd.congr_of_eventuallyEq h
  exact ⟨by simp [glue,hx],hs.deriv,hs.differentiableAt⟩

lemma glue_zero (ha : Flat a) (hb : Flat b) :
    HasDerivAt (glue a b) 0 0 := by
  have hl : HasDerivWithinAt (glue a b) 0 (Iic 0) 0 := by
    have hd := hb.reg.differentiableAt.hasDerivAt.comp_of_eq (0:ℝ)
      (hasDerivAt_id' 0).fun_neg (neg_zero.symm)
    rw [hb.slope,zero_mul] at hd
    apply hd.hasDerivWithinAt.congr
    · intro x hx
      rcases (show x ≤ 0 from hx).eq_or_lt with he|he
      · simp [he,glue,ha.zero,hb.zero]
      simp [glue,he.not_ge]
    · simp [glue,ha.zero,hb.zero]
  have hr : HasDerivWithinAt (glue a b) 0 (Ici 0) 0 := by
    have hd := ha.reg.differentiableAt.hasDerivAt
    rw [ha.slope] at hd
    exact hd.hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
  simpa using hl.union hr

lemma sides {P : ℝ → Prop} (h₀ : P 0) (hp : ∀ᶠ x in 𝓝[>] 0, P x)
    (hn : ∀ᶠ x in 𝓝[>] 0, P (-x)) : ∀ᶠ x in 𝓝 0, P x := by
  apply both_sides h₀ _ (eventually_nhdsWithin_iff.mp hp)
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hn)] with x hx hn'
  simpa using hx (neg_pos.mpr hn')

theorem glue_c1 (ha : Flat a) (hb : Flat b) :
    ContDiffAt ℝ 1 (glue a b) 0 := by
  have hz := glue_zero ha hb
  have hc : ContinuousAt (deriv (glue a b)) 0 := by
    rw [ContinuousAt,hz.deriv]
    have h₁ := ha.reg.deriv.continuousAt.tendsto
    have h₂ := hb.reg.deriv.continuousAt.tendsto.neg
    rw [ha.slope] at h₁
    rw [hb.slope,neg_zero] at h₂
    intro U hU
    change ∀ᶠ x in 𝓝 (0:ℝ), deriv (glue a b) x ∈ U
    apply sides (by rw [hz.deriv]; exact mem_of_mem_nhds hU)
    · filter_upwards [glue_pos ha b,small (h₁.eventually hU)] with x he hx
      rwa [he.2.1]
    filter_upwards [glue_neg hb a,small (h₂.eventually hU)] with x he hx
    rwa [he.2.1]
  let u := {x | ContinuousAt (deriv (glue a b)) x ∧ DifferentiableAt ℝ (glue a b) x}
  have hu : u ∈ 𝓝 0 := by
    change ∀ᶠ x in 𝓝 (0:ℝ), x ∈ u
    apply sides ⟨hc,hz.differentiableAt⟩
    · filter_upwards [pos_right,small ha.reg.eventually_analyticAt] with x hx he
      have h : glue a b =ᶠ[𝓝 x] a :=
        (eventually_gt_nhds hx).mono fun _ ht => ite_eq_left ht.le
      have hg := he.congr h.symm
      exact ⟨hg.deriv.continuousAt,hg.differentiableAt⟩
    filter_upwards [pos_right,small hb.reg.eventually_analyticAt] with x hx he
    have h : glue a b =ᶠ[𝓝 (-x)] fun y => b (-y) :=
      (eventually_lt_nhds (neg_neg_of_pos hx)).mono fun _ ht => ite_eq_right ht.not_ge
    have hf : AnalyticAt ℝ (fun y : ℝ => b (-y)) (-x) :=
      he.comp_of_eq (analyticAt_id.neg) (neg_neg x)
    have hg := hf.congr h.symm
    exact ⟨hg.deriv.continuousAt,hg.differentiableAt⟩
  rw [contDiffAt_one_iff]
  refine ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ (deriv (glue a b) x),u,hu,
    fun x hx => ?_,fun x hx => hx.2.hasDerivAt.hasFDerivAt⟩
  have ht : ContinuousAt (deriv (glue a b)) x := hx.1
  exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuousAt.comp ht |>.continuousWithinAt

lemma smooth_glue (ha : Flat a) (hb : Flat b) : Smooth (glue a b) := by
  have hz : glue a b 0 = 0 := by simp [glue,ha.zero]
  have hd := glue_zero ha hb
  refine ⟨hz,hd.deriv,glue_c1 ha hb,sides ⟨hd.differentiableAt,by simp [hz,hd.deriv]⟩ ?_ ?_⟩
  · filter_upwards [glue_pos ha b,small ha.slope_small,small ha.value_small] with x he hp hv
    rw [he.1,he.2.1]
    exact ⟨he.2.2,hv,hp⟩
  filter_upwards [glue_neg hb a,small hb.slope_small,small hb.value_small] with x he hp hv
  rw [he.1,he.2.1,abs_neg,abs_neg]
  exact ⟨he.2.2,hv,hp⟩

structure Guard (V : Fields ι Plane) (a d : ℝ → ℝ) (H : ℝ) : Prop where
  upper : Smooth a
  lower : Smooth d
  pos : 0 < H
  safe : ∀ᶠ x in 𝓝 0, ∀ i, SafeAt (V i) a d H x

theorem Guard.graph_c1 {H : ℝ} (g : Guard V a d H) (t : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => mix (H*p.1) (a p.2) (d p.2)) (t,0) := by
  have ha : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => a p.2) (t,0) :=
    g.upper.c1.comp (f := fun p : ℝ × ℝ => p.2) (t,0) contDiffAt_snd
  have hd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => d p.2) (t,0) :=
    g.lower.c1.comp (f := fun p : ℝ × ℝ => p.2) (t,0) contDiffAt_snd
  unfold mix
  exact (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst))).mul ha).add
    ((contDiffAt_const.mul contDiffAt_fst).mul hd)

theorem guard_sides [Finite ι] (hV : Regular V) (h₀ : ∀ i, 0 ≤ (V i 0).2)
    (h₁ : ∃ a d, Side V a d) (h₂ : ∃ a d, Side (push flipX V) a d) :
    ∃ a d H, Guard V a d H := by
  obtain ⟨u,v,hp⟩ := h₁
  obtain ⟨w,z,hn⟩ := h₂
  obtain ⟨H,hH,he,he'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hp.uniform hV).and (hn.uniform (hV.push flipX)))).exists
  have ha := smooth_glue hp.left hn.left
  have hd := smooth_glue hp.right hn.right
  refine ⟨_,_,_,ha,hd,hH,sides ?_ ?_ ?_⟩
  · intro i θ _
    simp only [ha.zero,hd.zero,ha.slope,hd.slope,mix,rate,mul_zero,sub_zero,add_zero]
    exact h₀ i
  · filter_upwards [he,glue_pos hp.left w,glue_pos hp.right z] with x hx h₁ h₂ i θ ht
    rw [h₁.1,h₂.1,h₁.2.1,h₂.2.1]
    exact hx i θ ht
  filter_upwards [he',glue_neg hn.left u,glue_neg hn.right v] with x hx h₁ h₂ i θ ht
  rw [h₁.1,h₂.1,h₁.2.1,h₂.2.1]
  have hh := hx i θ ht
  simp only [rate,push,flipX_apply,flipX_back,neg_mul,sub_neg_eq_add] at hh
  rw [show mix θ (-deriv w x) (-deriv z x) = -mix θ (deriv w x) (deriv z x)
    by unfold mix; ring,rate,mul_neg,sub_neg_eq_add,neg_mul]
  exact hh

theorem Missing.guard [Finite ι] (h : Missing V T) (hT : 0 < T) (hV : Regular V)
    (hv : Axis V) : ∃ a d H, Guard V a d H := by
  exact guard_sides hV (h.nonneg hT hV hv) (h.side hT hV hv)
    (h.flip_x.side hT (hV.push flipX) hv.flip_x)

end Switching.Low

