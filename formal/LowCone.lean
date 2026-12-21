module
public import MCSSStatementBase

public import LowSpan
public import AnalyticFactor

@[expose] public section

/-! The balanced positive coefficients in the full plane case. Only two independent columns are varied. Analytic division removes the small time scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} [Fintype ι] {V : Fields ι Plane}
  {G : (ι → ℝ) → Plane} {a : ι → ℝ} {A : (ι → ℝ) →L[ℝ] Plane}

theorem Spans.columns (h : Spans V) (hA : ∀ d, A d = ∑ i, d i • V i 0) :
    ∃ i j : ι, i ≠ j ∧ ∃ B : Plane →L[ℝ] (ι → ℝ),
      (∀ p, A (B p) = p) ∧ ∀ k, k ≠ i → k ≠ j → ∀ p, B p k = 0 := by
  classical
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hn : X ≠ 0 := fun he => by simpa [X] using DFunLike.congr_fun he (1,0)
  obtain ⟨i,hi⟩ := h X hn
  let u := V i 0
  change u.1 < 0 at hi
  let L := u.1 • Y - u.2 • X
  have hL : L ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun he (0,1)
    exact hi.ne (by simpa [L,X,Y] using hz)
  obtain ⟨j,hj⟩ := h L hL
  let v := V j 0
  let D := u.1*v.2 - u.2*v.1
  change D < 0 at hj
  have hne : i ≠ j := by
    intro he
    have hz : v = u := by simp [v,u,he]
    simp [D,hz,mul_comm] at hj
  let e (k : ι) : ι → ℝ := fun l => if l = k then 1 else 0
  have he (k : ι) : A (e k) = V k 0 := by rw [hA]; simp [e,ite_smul]
  let B : Plane →L[ℝ] (ι → ℝ) :=
    { toFun := fun p => ((p.1*v.2 - p.2*v.1)/D) • e i + ((u.1*p.2 - u.2*p.1)/D) • e j
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring
      cont := by fun_prop }
  refine ⟨i,j,hne,B,fun p => ?_,fun k hki hkj p => ?_⟩
  · change A (_ • e i + _ • e j) = p
    rw [map_add,map_smul,map_smul,he,he]
    have hd := hj.ne
    change _ • u + _ • v = p
    ext <;> simp <;> field_simp <;> unfold D <;> ring
  simp [B,e,hki,hkj]

lemma divide_plane {f : ℝ × Plane → Plane}
    (hf : AnalyticAt ℝ f 0) (hz : ∀ y, f (0,y) = 0) :
    ∃ g : ℝ × Plane → Plane, AnalyticAt ℝ g 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × Plane), f p = p.1 • g p := by
  let L : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
    (ContinuousLinearMap.inr ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hl : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro p
    change ‖((0:ℝ),p.2)‖ ≤ 1 * ‖p‖
    simp [Prod.norm_def]
  have he : ‖((1,0) : ℝ × Plane)‖ ≤ 1 := by simp [Prod.norm_def]
  have hg : ∀ p, p-L p = p.1 • ((1,0) : ℝ × Plane) := by
    intro p
    change p - ((0:ℝ),p.2) = _
    exact Prod.ext (by simp) (by simp)
  obtain ⟨a,ha,ha'⟩ := AnalyticDivision.factor ((analytic_fst _).comp hf) hl he hg
  obtain ⟨b,hb,hb'⟩ := AnalyticDivision.factor ((analytic_snd _).comp hf) hl he hg
  refine ⟨fun p => (a p,b p),ha.prod hb,?_⟩
  filter_upwards [ha',hb'] with p hp hq
  have h₀ : f (L p) = 0 := hz _
  exact Prod.ext (by simpa [h₀] using hp) (by simpa [h₀] using hq)

theorem normalized_endpoint (hg : AnalyticAt ℝ G 0) (h₀ : G 0 = 0)
    {b : Plane → (ι → ℝ)} (hb : AnalyticAt ℝ b 0)
    (hd : ∀ x, fderiv ℝ G 0 (b x) = x) :
    ∃ q : ℝ × Plane → Plane, AnalyticAt ℝ q 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × Plane), G (p.1 • b p.2) = p.1 • q p) ∧
      ∀ᶠ x in 𝓝 0, q (0,x) = x := by
  let f := fun p : ℝ × Plane => G (p.1 • b p.2)
  have hf : AnalyticAt ℝ f 0 :=
    hg.comp_of_eq ((analytic_fst _).smul (hb.comp_of_eq (analytic_snd (0:ℝ × Plane)) rfl)) (by simp)
  obtain ⟨q,hq,he⟩ := divide_plane hf (by simp [f,h₀])
  refine ⟨q,hq,he,?_⟩
  have hs : Tendsto (fun x : Plane => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hs.eventually hq.eventually_analyticAt,
    hs.eventually (eventually_eventually_nhds.mpr he)] with x ha he'
  have ht : AnalyticAt ℝ (fun t => q (t,x)) (0:ℝ) :=
    ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hh := (hasDerivAt_id' (0:ℝ)).smul ht.differentiableAt.hasDerivAt
  rw [zero_smul,one_smul,zero_add] at hh
  have hv : HasDerivAt (fun t : ℝ => f (t,x)) (q (0,x)) 0 :=
    hh.congr_of_eventuallyEq ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he')
  have hs' := (hasDerivAt_id' (0:ℝ)).smul_const (b x)
  rw [one_smul] at hs'
  have hl := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs' (zero_smul _ _).symm
  exact (hv.unique hl).trans (hd x)

theorem solve_scaled (hg : AnalyticAt ℝ G 0) (h₀ : G 0 = 0)
    {b : Plane → (ι → ℝ)} (hb : AnalyticAt ℝ b 0)
    (hd : ∀ x, fderiv ℝ G 0 (b x) = x) :
    ∃ g : ℝ × Plane → Plane, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × Plane), G (p.1 • b (g p)) = p.1 • p.2 := by
  obtain ⟨q,hq,he,hh⟩ := normalized_endpoint hg h₀ hb hd
  obtain ⟨g,hg,hz,hr,_⟩ := implicit_id hq hh
  refine ⟨g,hg,hz,?_⟩
  have ht : Tendsto (fun p => (p.1,g p)) (𝓝 (0:ℝ × Plane)) (𝓝 0) := by
    have hv := hg.continuousAt.tendsto
    rw [hz] at hv
    exact continuousAt_fst.tendsto.prodMk_nhds hv
  filter_upwards [hr,ht.eventually he] with p hp hv
  exact hv.trans (congrArg (p.1 • ·) hp)

end Switching.Low

