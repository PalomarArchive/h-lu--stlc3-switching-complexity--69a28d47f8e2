module
public import MCSSStatementBase

public import LowChart

@[expose] public section

/-! Analytic orbit graphs and the side of the returning trajectory. The graph of an incoming field is defined with signed parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

def residual (f : Plane → Plane) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x,a x)).2 - (f (x,a x)).1 * deriv a x

structure Flat (a : ℝ → ℝ) : Prop where
  reg : AnalyticAt ℝ a 0
  zero : a 0 = 0
  slope : deriv a 0 = 0

structure Orbit (f : Plane → Plane) (a : ℝ → ℝ) : Prop extends Flat a where
  equation : ∀ᶠ x in 𝓝 0, residual f a x = 0
  returns : ∃ B : Rect f, ∀ᶠ q in 𝓝 0,
    (B.height q < 0 ↔ q.2 < a q.1) ∧ (B.height q = 0 ↔ q.2 = a q.1)

variable {a : ℝ → ℝ}

lemma Flat.lim (ha : Flat a) : Tendsto (fun t => (t,a t)) (𝓝 0) (𝓝 0) :=
  plane_lim ha.reg ha.zero

lemma Rect.level (B : Rect f) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ a 0 = 0 ∧ ∀ᶠ q in 𝓝 0,
    (B.height q < 0 ↔ q.2 < a q.1) ∧ (B.height q = 0 ↔ q.2 = a q.1) := by
  have hax : ∀ᶠ y in 𝓝 0, B.height (0,y) = y := B.axis.mono fun _ h => congrArg Prod.snd h
  obtain ⟨g,hg,h₀,hr,_⟩ := implicit_id B.height_reg hax
  let a : ℝ → ℝ := fun x => g (x,0)
  have ha : AnalyticAt ℝ a 0 :=
    hg.comp (f := fun x : ℝ => (x,(0:ℝ))) (analyticAt_id.prod analyticAt_const)
  have ha₀ : a 0 = 0 := h₀
  refine ⟨a,ha,ha₀,?_⟩
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : ∀ᶠ x in 𝓝 0, B.height (x,a x) = 0 := ht.eventually hr
  have hx := (plane_lim ha ha₀).comp fst_lim
  have hh : Tendsto (fun q : Plane => (q,(q.1,a q.1))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds hx
  filter_upwards [hh.eventually B.diff,fst_lim.eventually he] with q hd h
  change (B.coord (q.1,a q.1)).2 = 0 at h
  simp [h,Prod.norm_def] at hd
  have ho := order_half (x := B.height q) (y := q.2 - a q.1) (by
    simpa [height] using hd.2)
  have heq : B.height q = 0 ↔ q.2 - a q.1 = 0 := by
    simp only [le_antisymm_iff,← not_lt,ho.1,ho.2]
  exact ⟨ho.2.trans sub_neg,heq.trans sub_eq_zero⟩

def trace (f : Plane → Plane) (t : ℝ) := flow f (t,0)

lemma trace_zero (hf : AnalyticAt ℝ f 0) : trace f 0 = 0 := flow_zero hf
lemma trace_reg (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (trace f) 0 :=
  (flow_analytic hf).comp (f := fun t : ℝ => (t,(0:Plane))) (analyticAt_id.prod analyticAt_const)
lemma trace_lim (hf : AnalyticAt ℝ f 0) : Tendsto (trace f) (𝓝 0) (𝓝 0) :=
  lim_zero (trace_reg hf).continuousAt (trace_zero hf)

lemma Rect.orbit (B : Rect f) : ∃ a, Orbit f a := by
  obtain ⟨a,ha,h₀,hs⟩ := B.level
  have hp := B.along.1
  have ht : Tendsto (fun t : ℝ => (t*(f 0).1,(0:ℝ))) (𝓝 0) (𝓝 0) := by
    apply lim_zero (by fun_prop)
    simp
  have hh : (fun t => a (trace f t).1) =ᶠ[𝓝 0] fun t => (trace f t).2 := by
    filter_upwards [ht.eventually B.left,(trace_lim B.hf).eventually hs] with t hl he
    simp only [chart,mul_div_cancel_right₀ _ hp] at hl
    exact ((he.2.mp (congrArg Prod.snd hl))).symm
  have ht' : Tendsto (fun t : ℝ => (t,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hd : ∀ᶠ t in 𝓝 0, residual f a (trace f t).1 = 0 := by
    filter_upwards [hh.eventuallyEq_nhds,(fst_lim.comp (trace_lim B.hf)).eventually
      ha.eventually_analyticAt,ht'.eventually (flow_deriv B.hf)] with t he h₁ h₂
    have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (trace f) (f (trace f t)) t from h₂)
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (trace f) (f (trace f t)) t from h₂)
    have h₃ : deriv a (trace f t).1 * (f (trace f t)).1 = (f (trace f t)).2 :=
      (h₁.differentiableAt.hasDerivAt.comp t hx).unique
        (hy.congr_of_eventuallyEq he)
    rw [residual,show a (trace f t).1 = (trace f t).2 from he.self_of_nhds,Prod.mk.eta,mul_comm,sub_eq_zero]
    exact h₃.symm
  have he : ∀ᶠ x in 𝓝 0, residual f a x = 0 := by
    have hx := plane_lim ha h₀
    filter_upwards [hx.eventually hs,hx.eventually B.right,
      (B.time_lim.comp hx).eventually hd] with x hx₁ hx₂ hx₃
    have hr : trace f (B.time (x,a x)) = (x,a x) := by
      have h' : (B.coord (x,a x)).2 = 0 := hx₁.2.mpr rfl
      rw [chart,h'] at hx₂
      exact hx₂
    change residual f a (trace f (B.time (x,a x))).1 = 0 at hx₃
    rwa [hr] at hx₃
  have hz := he.self_of_nhds
  rw [residual,h₀,show ((0,0):Plane) = 0 from rfl,B.along.2,zero_sub,neg_eq_zero,
    mul_eq_zero] at hz
  exact ⟨a,⟨⟨ha,h₀,hz.resolve_left hp⟩,he,B,hs⟩⟩

lemma orbit_exists (hf : AnalyticAt ℝ f 0) (h : Along f) : ∃ a, Orbit f a :=
  (rect_exists hf h).some.orbit

lemma Orbit.outward (ha : Orbit (V i) a) (hi : Out (V i)) (hT : 0 < T) :
    ∀ᶠ x in 𝓝[>] 0, Short V T 1 (x,a x) := by
  obtain ⟨B,hB⟩ := ha.returns
  filter_upwards [pos_right, small (ha.lim.eventually hB),
    small (ha.lim.eventually (B.forward hT))] with x hx he hf
  have h₀ : B.height (x,a x) = 0 := he.2.mpr rfl
  obtain hs := hf (mul_pos hx hi.1)
  rw [h₀] at hs
  obtain ⟨s,h⟩ := hs
  exact ⟨single s,le_rfl,by rwa [single_time]⟩

end Switching.Low

