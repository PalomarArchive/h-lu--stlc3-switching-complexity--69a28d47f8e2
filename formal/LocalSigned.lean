module
public import MCSSStatementBase

public import LocalAction

@[expose] public section

/-! Compositions and parameter changes preserve both properties.
Positive shifts yield short words. At zero shift the two maps undo one another. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}

variable {F G H J : Action X E}

def Cancels (F G : Action X E) : Prop :=
  ∀ᶠ p in 𝓝 (0:X × E), G (0,p.1,F (0,p)) = p.2

structure Reversible (V : Fields ι E) (F G : Action X E) : Prop where
  forward : Produces V F
  backward : Produces V G
  left : Cancels F G
  right : Cancels G F

lemma Reversible.symm (h : Reversible V F G) : Reversible V G F :=
  ⟨h.backward,h.forward,h.right,h.left⟩

lemma Produces.signed (h : Produces V F) :
    Tendsto (fun p : X × E => (p.1,F (0,p))) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.tendsto.prodMk_nhds (h.lim.comp (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma cancel_chain (h : Reversible V F G) (h' : Reversible V H J) :
    Cancels (chain F H) (chain J G) := by
  filter_upwards [h.left,h.forward.signed.eventually h'.left] with p h₁ h₂
  change G (0,p.1,J (0,p.1,H (0,p.1,F (0,p)))) = p.2
  rw [h₂,h₁]

lemma Reversible.chain (h : Reversible V F G) (h' : Reversible V H J) :
    Reversible V (Access.chain F H) (Access.chain J G) :=
  ⟨h.forward.chain h'.forward,h'.backward.chain h.backward,cancel_chain h h',
    cancel_chain h'.symm h.symm⟩

lemma Reversible.change (h : Reversible V F G) {B : Y → X}
    (hb : AnalyticAt ℝ B 0) (he : B 0 = 0) :
    Reversible V (Access.change F B) (Access.change G B) := by
  have hu : Tendsto (fun p : Y × E => (B p.1,p.2)) (𝓝 0) (𝓝 0) :=
    ((lim_zero hb.continuousAt he).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  exact ⟨h.forward.change hb he,h.backward.change hb he,hu.eventually h.left,hu.eventually h.right⟩

def empty (X E : Type) : Action X E := fun p => p.2.2

lemma reversible_empty (V : Fields ι E) : Reversible V (empty X E) (empty X E) := by
  have h : Produces V (empty X E) :=
    ⟨(analytic_snd _).comp (analytic_snd _),rfl,0,fun _ ht => ⟨univ,univ_mem,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => ⟨.nil _,le_rfl,ht⟩⟩⟩
  exact ⟨h,h,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

variable [CompleteSpace E]

def oneStep (F : E → E) : Action ℝ E := fun p => Low.flow F (p.1+p.2.1,p.2.2)

lemma step_paths (hV : Regular V) (i) : Produces V (oneStep (V i)) := by
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ × E => (p.1+p.2.1,p.2.2)) 0 :=
    ((analytic_fst _).add ((analytic_fst _).comp (analytic_snd _))).prod
      ((analytic_snd _).comp (analytic_snd _))
  have he := lim_zero h₁.continuousAt (by simp)
  refine ⟨(flow_analytic (hV i)).comp_of_eq h₁ (by simp),by simp [oneStep]; exact Low.flow_zero (hV i),
    1,fun T ht => ?_⟩
  obtain ⟨D,hD,hd⟩ := rectangle (he.eventually (flow_forward (hV i)))
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,pos_right,Two.small_lt ht] with s h hs hs'
  have hh : Continuous (fun v : ℝ => s+v) := by fun_prop
  filter_upwards [h,hh.continuousAt.eventually (Ioo_mem_nhds
    (show 0 < s+0 by simpa) (show s+0 < T by simpa))] with v hv hv' x hx
  obtain ⟨l,hl⟩ := hv x hx hv'.1
  exact ⟨single l,le_rfl,(single_time l).trans_lt (hl.trans_lt hv'.2)⟩

theorem one_step (hV : Regular V) (i) :
    Reversible V (oneStep (V i)) (change (oneStep (V i)) (fun x => -x)) := by
  have h := step_paths hV i
  refine ⟨h,h.change analyticAt_id.neg neg_zero,?_,?_⟩
  · filter_upwards [flow_inverse (hV i)] with ⟨t,x⟩ he
    simpa only [change,oneStep,zero_add] using he
  have ht : Tendsto (fun p : ℝ × E => (-p.1,p.2)) (𝓝 0) (𝓝 0) :=
    (lim_zero continuousAt_fst.neg (by simp)).prodMk_nhds continuousAt_snd.tendsto
  filter_upwards [ht.eventually (flow_inverse (hV i))] with ⟨t,x⟩ he
  simpa only [change,oneStep,zero_add,neg_neg] using he

end Switching.Access
