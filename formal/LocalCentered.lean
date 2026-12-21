module
public import MCSSStatementBase

public import LocalIncrease

@[expose] public section

/-! Select transverse points arbitrarily close to zero. The inverse
of each fixed prefix recenters the enlarged analytic patch at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F G : Action (X × U) E} {t : X} {a : U}

lemma face_reg (h : AnalyticAt ℝ F (0,(t,a),0)) :
    AnalyticAt ℝ (face F t) a :=
  h.comp_of_eq (f := fun u => ((0:ℝ),(t,u),(0:E)))
    (analyticAt_const.prod ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)) rfl

lemma slice_reg {F : Action X E} {x : E} (h : AnalyticAt ℝ F (0,t,x)) :
    AnalyticAt ℝ (slice F t) x :=
  h.comp_of_eq (f := fun u => ((0:ℝ),t,u))
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl

def Immersed (F : Action (X × U) E) (t : X) : Prop :=
  face F t 0 = 0 ∧ Function.Injective (fderiv ℝ (face F t) 0)

lemma Reversible.near [CompleteSpace E] (h : Reversible V F G) :
    ∀ᶠ p in 𝓝 (0:X × U), AnalyticAt ℝ (face F p.1) p.2 ∧
      slice G p (face F p.1 p.2) = 0 ∧
      AnalyticAt ℝ (slice G p) (face F p.1 p.2) ∧
      Function.Injective (fderiv ℝ (slice G p) (face F p.1 p.2)) := by
  have h₀ : Tendsto (fun p : X × U => (p,(0:E))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₁ : Tendsto (fun p : (X × U) × E => ((0:ℝ),p)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₂ := h.forward.signed.comp h₀
  filter_upwards [(h₁.comp h₀).eventually h.forward.reg.eventually_analyticAt,
    h₀.eventually h.left,(h₁.comp h₂).eventually h.backward.reg.eventually_analyticAt,
    h₂.eventually (eventually_eventually_nhds.mpr h.right)] with p hf hs hg he
  have hi : slice G p (face F p.1 p.2) = 0 := hs
  have hj : AnalyticAt ℝ (slice G p) (face F p.1 p.2) := slice_reg hg
  refine ⟨face_reg hf,hi,hj,inverse_deriv (slice F p) _ _ ?_ hj ?_⟩
  · rw [hi]
    exact slice_reg hf
  have ht : Tendsto (fun y : E => (p,y)) (𝓝 (face F p.1 p.2)) (𝓝 (p,face F p.1 p.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually he

variable [FiniteDimensional ℝ E]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma expand_immersed {B : E → E} (hp : AnalyticAt ℝ (face F t) a)
    (hi : Function.Injective (fderiv ℝ (face F t) a))
    (hb : Ready B (face F t a)) (hn : ¬∃ v, fderiv ℝ (face F t) a v = B (face F t a))
    (he : slice G (t,a) (face F t a) = 0)
    (hg : AnalyticAt ℝ (slice G (t,a)) (face F t a))
    (hj : Function.Injective (fderiv ℝ (slice G (t,a)) (face F t a))) :
    Immersed (expand F G B) (t,a) := by
  rw [Immersed,face_expand]
  refine ⟨?_,raise hp hi hb hn hg hj⟩
  simp only [Function.comp_apply,Prod.fst_zero,Prod.snd_zero,add_zero,extra,hb.starts.self_of_nhds,he]

variable [FiniteDimensional ℝ U] [Finite ι]

theorem choose_step (hV : Regular V) (hs : Low.STLC V)
    (h : Reversible (-V) F G) (hi : ∃ᶠ t in 𝓝 0, Immersed F t)
    (hd : Module.finrank ℝ U < Module.finrank ℝ E) :
    ∃ i, ∃ᶠ p in 𝓝 0, Immersed (expand F G ((-V) i)) p := by
  apply frequently_exists.mp
  refine frequently_iff.mpr fun {S} hS => ?_
  obtain ⟨A,hA,D,hD,h₁⟩ := mem_nhds_prod_iff.mp (inter_mem hS h.near)
  obtain ⟨t,⟨h₀,ht⟩,hA'⟩ := (hi.and_eventually hA).exists
  have he (a) (ha : a ∈ D) := h₁ (show (t,a) ∈ A ×ˢ D from ⟨hA',ha⟩)
  have hp : AnalyticAt ℝ (face F t) 0 := (he 0 (mem_of_mem_nhds hD)).2.1
  have hr : ∀ᶠ u in 𝓝 0, ∀ i, Ready ((-V) i) (face F t u) :=
    (lim_zero hp.continuousAt h₀).eventually (eventually_all.mpr fun i =>
      ready_near (hV i).neg)
  obtain ⟨a,⟨i,hi⟩,ha,hj,hr⟩ := ((transverse hV hs hp h₀ ht hd).and_eventually
    (Eventually.and hD ((nearby_injective hp ht).and hr))).exists
  obtain ⟨hm,hp,he,hg,hg'⟩ := he a ha
  exact ⟨(t,a),hm,i,expand_immersed hp hj (hr i) hi he hg hg'⟩

def HasImmersion (V : Fields ι E) (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
    (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
    (F G : Action (X × U) E), Module.finrank ℝ U = n ∧ Reversible (-V) F G ∧
    ∃ᶠ t in 𝓝 0, Immersed F t

theorem immersions (hV : Regular V) (hs : Low.STLC V) {n : ℕ}
    (hd : n ≤ Module.finrank ℝ E) : HasImmersion V n := by
  induction n with
  | zero =>
    let U := Fin 0 → ℝ
    refine ⟨U,inferInstance,inferInstance,inferInstance,U,inferInstance,inferInstance,
      inferInstance,_,_,by simp [U],reversible_empty (-V),?_⟩
    exact (Eventually.of_forall (fun _ => ⟨rfl,fun _ _ _ => Subsingleton.elim _ _⟩)).frequently
  | succ n ih =>
    obtain ⟨X,hX,hX',hXd,U,hU,hU',hUd,F,G,rfl,h,hf⟩ := ih (by omega)
    obtain ⟨i,hi⟩ := choose_step hV hs h hf hd
    obtain ⟨R,hr⟩ := expand_reverse (V := -V) (fun i => (hV i).neg) h i
    exact ⟨X × U,inferInstance,inferInstance,inferInstance,ℝ × U,inferInstance,
      inferInstance,inferInstance,_,_,by rw [Module.finrank_prod,Module.finrank_self,add_comm],hr,hi⟩

end Switching.Access
