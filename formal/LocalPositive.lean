module
public import MCSSStatementBase

public import LocalDeterminant

@[expose] public section

/-! Nonvanishing at signed parameters forces nonvanishing in
the positive region by the analytic identity theorem. -/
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

omit [NormedSpace ℝ X] in
lemma split_near {P : ℝ × X → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 0, P (s,t) := by
  obtain ⟨A,hA,B,hB,he⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [Low.small hA] with s hs
  filter_upwards [hB] with t ht
  exact he (show (s,t) ∈ A ×ˢ B from ⟨hs,ht⟩)

theorem positive_shift {J : ℝ × X → ℝ} {P : ℝ → X → Prop}
    (hJ : ∀ᶠ p in 𝓝 (0:ℝ × X), AnalyticAt ℝ J p)
    (hn : ∃ᶠ t in 𝓝 0, J (0,t) ≠ 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 0, P s t) :
    ∃ s t, P s t ∧ J (s,t) ≠ 0 := by
  obtain ⟨r,hr,he⟩ := Low.nr hJ
  obtain ⟨t,ht,hb⟩ := (hn.and_eventually (closedBall_mem_nhds (0:X) hr)).exists
  have ht' := mem_closedBall_zero_iff.mp hb
  have h₀ := he (0,t) (by rw [Prod.norm_def,norm_zero]; exact max_le hr.le ht')
  have hu : ContinuousAt (fun s => J (s,t)) 0 :=
    h₀.continuousAt.comp_of_eq (continuousAt_id.prodMk_nhds continuousAt_const) rfl
  obtain ⟨s,hs,hp,hs',hh⟩ := tiny (h.and ((Two.small_lt hr).and
    (Low.small (hu.eventually (eventually_ne_nhds ht)))))
  have ha : AnalyticOnNhd ℝ (fun u => J (s,u)) (closedBall (0:X) r) := by
    intro u hu
    have h' := he (s,u) (by
      rw [Prod.norm_def,Real.norm_of_nonneg hs.le]; exact max_le hs'.le (mem_closedBall_zero_iff.mp hu))
    exact h'.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  by_contra! hx
  have hg : (fun u => J (s,u)) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
    hp.mono fun u h => hx s u h
  have hq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall (0:X) r).isPreconnected (mem_closedBall_self hr.le) hg
  exact hh (hq hb)

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

def Selected (V : Fields ι E) (T : ℝ) : Prop :=
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
    (W : U × E → E) (k : ℕ), AnalyticAt ℝ W 0 ∧ W 0 ∈ all V T ∧
    Function.Surjective (fderiv ℝ (fun u => W (u,0)) 0) ∧
    ∀ᶠ q in 𝓝 0, ∃ m : Trip (-V) q.2 (W q), m.len ≤ k ∧ m.time < T

theorem select (hs : Low.STLC V) (ht : 0 < T)
    (hd : Module.finrank ℝ U = Module.finrank ℝ E)
    (hf : Produces (-V) F) (hi : ∃ᶠ t in 𝓝 0, Immersed F t) :
    Selected V T := by
  let e : E ≃ₗ[ℝ] U := LinearEquiv.ofFinrankEq _ _ hd.symm
  have hn : ∃ᶠ t in 𝓝 0, jac e F (0,t) ≠ 0 :=
    hi.mono fun t hh => (jac_iff _ _ _).mpr hh.2
  obtain ⟨k,hk⟩ := hf.paths
  obtain ⟨D,hD,hh⟩ := hk T ht
  have h₀ : Tendsto (fun p : ℝ × X => point (E := E) p (0:U)) (𝓝 0) (𝓝 0) :=
    lim_zero (by unfold point; fun_prop) rfl
  have h₁ := split_near (h₀.eventually (hf.reg.eventually_analyticAt.and
    (hf.lim.eventually (mem_interior_iff_mem_nhds.mp (hs T ht)))))
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 0, ∀ᶠ q in 𝓝 (t,(0:U)), ∀ x ∈ D,
      ∃ m : Trip (-V) x (F (s,q,x)), m.len ≤ k ∧ m.time < T := by
    have hu : Tendsto (fun t : X => (t,(0:U))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hh.mono fun _ h => hu.eventually (eventually_eventually_nhds.mpr h)
  obtain ⟨s,t,⟨⟨ha,hb⟩,hc⟩,hj⟩ := positive_shift (jac_analytic e hf.reg) hn
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 0, _ from
      (h₁.and h₂).mono fun _ h => h.1.and h.2)
  let W := fun q : U × E => F (s,(t,q.1),q.2)
  refine ⟨U,inferInstance,inferInstance,inferInstance,W,k,?_,hb,?_,?_⟩
  · exact ha.comp_of_eq (analyticAt_const.prod
      ((analyticAt_const.prod (analytic_fst _)).prod (analytic_snd _))) rfl
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (columns F (s,t)).toLinearMap)).mp ((jac_iff _ _ _).mp hj)
  have hu : Tendsto (fun p : U × E => (t,p.1)) (𝓝 0) (𝓝 (t,0)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [hu.eventually hc,continuousAt_snd.tendsto.eventually hD] with q h h'
  exact h _ h'

end Switching.Access
