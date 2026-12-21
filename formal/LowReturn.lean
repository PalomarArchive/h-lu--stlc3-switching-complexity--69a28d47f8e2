module
public import MCSSStatementBase

public import LowCone
public import LowLists

@[expose] public section

/-! Analytic returns for every sufficiently small scale. Each label occurs exactly once and nearby targets use the same order. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} [Fintype ι] {V : Fields ι Plane}
  {G : (ι → ℝ) → Plane} {a : ι → ℝ} {A : (ι → ℝ) →L[ℝ] Plane}

def order (ι : Type) [Fintype ι] := (Finset.univ : Finset ι).toList

def itinerary (w : List ι) (d : ι → ℝ) := w.reverse.map (fun i => (i,d i))

lemma endpoint_list (hV : Regular V) (w : List ι) :
    ∀ᶠ d in 𝓝 (0:ι → ℝ), d ∈ orthant ι →
      Path V (itinerary w d) 0 (endpoint V w d) ∧ Physical.duration (itinerary w d) = spent w d := by
  induction w with
  | nil => exact Eventually.of_forall fun _ _ => ⟨rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨hh,h₀⟩ := endpoint_analytic hV w
    have ht : Tendsto (fun d => (d i,endpoint V w d)) (𝓝 (0:ι → ℝ)) (𝓝 0) := by
      have he := ((continuous_apply i).tendsto (0:ι → ℝ)).prodMk_nhds hh.continuousAt.tendsto
      rw [h₀] at he
      exact he
    filter_upwards [ih,ht.eventually (flow_forward (hV i))] with d hd hs hp
    obtain ⟨hw,hv⟩ := hd hp
    obtain ⟨s,h⟩ := hs (hp i)
    rw [show itinerary (i::w) d = itinerary w d ++ [(i,d i)] by simp [itinerary]]
    refine ⟨hw.append ⟨_,s.seg h,rfl⟩,?_⟩
    simp [Physical.duration_append,hv,spent,Physical.duration,add_comm]

theorem Spans.coefficients (h : Spans V) (hV : Regular V) :
    ∃ i j : ι, i ≠ j ∧ ∃ c : ℝ × Plane → (ι → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 ∈ orthant ι ∧
      (∀ k, k ≠ i → k ≠ j → ∀ p, c p k = c 0 k) ∧
      ∀ᶠ p in 𝓝 (0:ℝ × Plane), endpoint V (order ι) (p.1 • c p) = p.1 • p.2 := by
  classical
  let w := order ι
  let G := endpoint V w
  let A := fderiv ℝ G 0
  have hA (a : ι → ℝ) : A a = ∑ i, a i • V i 0 := by
    rw [show A a = _ from endpoint_differential hV w a]
    unfold w order
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  obtain ⟨_,a,ha,he⟩ := balance h A hA
  obtain ⟨i,j,hij,B,hB,hk⟩ := h.columns hA
  obtain ⟨hg,h₀⟩ := endpoint_analytic hV w
  let b := fun x => a+B x
  have hb : AnalyticAt ℝ b 0 := analyticAt_const.add (B.analyticAt _)
  have hd (x) : A (b x) = x := by simp [b,he,hB]
  obtain ⟨g,hg',hz,hh⟩ := solve_scaled hg h₀ hb hd
  refine ⟨i,j,hij,b ∘ g,hb.comp_of_eq hg' hz,?_,?_,hh⟩
  · simpa [hz,b] using ha
  intro k hi hj p
  simp [b,hk k hi hj]

lemma section_rank {g : Plane → (ι → ℝ)} (hf : AnalyticAt ℝ G (g 0))
    (hg : AnalyticAt ℝ g 0) (he : ∀ᶠ x in 𝓝 (0:Plane), G (g x) = x) :
    Function.Surjective (fderiv ℝ G (g 0)) := by
  have h₁ := hf.differentiableAt.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt (G ∘ g) (ContinuousLinearMap.id ℝ Plane) 0 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq he
  exact fun x => ⟨fderiv ℝ g 0 x,DFunLike.congr_fun (h₁.unique h₂) x⟩

theorem Spans.returns (h : Spans V) (hV : Regular V) {T : ℝ} (hT : 0 < T) :
    ∃ i j : ι, i ≠ j ∧ ∃ c : ℝ × Plane → (ι → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 ∈ orthant ι ∧
      (∀ k, k ≠ i → k ≠ j → ∀ p, c p k = c 0 k) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        Function.Surjective (fderiv ℝ (endpoint V (order ι)) (r • c (r,0))) ∧
        ∀ᶠ y in 𝓝 (0:Plane),
          let d := r • c (r,r⁻¹ • y)
          d ∈ orthant ι ∧ Physical.duration (itinerary (order ι) d) < T ∧
            Path V (itinerary (order ι) d) 0 y := by
  obtain ⟨i,j,hij,c,hc,hc₀,hfix,he⟩ := h.coefficients hV
  refine ⟨i,j,hij,c,hc,hc₀,hfix,?_⟩
  let w := order ι
  let G := endpoint V w
  have hg := (endpoint_analytic hV w).1
  have hd : Tendsto (fun p : ℝ × Plane => p.1 • c p) (𝓝 0) (𝓝 0) := by
    have ht := continuousAt_fst.tendsto.smul hc.continuousAt.tendsto
    simpa using ht
  have ht : ∀ᶠ d in 𝓝 (0:ι → ℝ), spent w d < T :=
    (spent_cont w).1.continuousAt.eventually (gt_mem_nhds (by rwa [(spent_cont w).2]))
  have hp := he.and ((hc.continuousAt.tendsto.eventually (open_orthant.mem_nhds hc₀)).and
    (hd.eventually (ht.and (endpoint_list hV w))))
  have hr : Tendsto (fun r : ℝ => (r,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [pos_right,small hp.curry_nhds,small (hr.eventually hc.eventually_analyticAt),
    small ((hd.comp hr).eventually hg.eventually_analyticAt)] with r hpos hv hc' hg'
  let f := fun y : Plane => r • c (r,r⁻¹ • y)
  have hf : AnalyticAt ℝ f 0 :=
    (hc'.comp_of_eq (f := fun y : Plane => (r,r⁻¹ • y))
      (analyticAt_const.prod (analyticAt_id.const_smul (c := r⁻¹)))
      (show (r,r⁻¹ • (0:Plane)) = (r,0) by simp)).const_smul (c := r)
  have h₀ : f 0 = r • c (r,0) := by simp [f]
  have hy : Tendsto (fun y : Plane => r⁻¹ • y) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:Plane)) (𝓝 0)).const_smul r⁻¹
  have hw : ∀ᶠ y in 𝓝 (0:Plane), G (f y) = y ∧ f y ∈ orthant ι ∧
      Physical.duration (itinerary w (f y)) < T ∧ Path V (itinerary w (f y)) 0 y := by
    filter_upwards [hy.eventually hv] with y hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
    have ho : f y ∈ orthant ι := fun k => mul_pos hpos (h₂ k)
    have heq : G (f y) = y := h₁.trans (smul_inv_smul₀ hpos.ne' _)
    obtain ⟨hpath,hl⟩ := h₄ ho
    change Path V (itinerary w (f y)) 0 (G (f y)) at hpath
    rw [heq] at hpath
    exact ⟨heq,ho,hl.trans_lt h₃,hpath⟩
  refine ⟨?_,hw.mono fun _ hx => hx.2⟩
  rw [← h₀]
  exact section_rank (by rw [h₀]; exact hg') hf (hw.mono fun _ hx => hx.1)

theorem Spans.plane_cover [Nonempty ι] (h : Spans V) (hV : Regular V) :
    Covers V (Fintype.card ι) := by
  intro T hT
  obtain ⟨_,_,_,c,_,_,_,hr⟩ := h.returns hV hT
  obtain ⟨r,_,_,hw⟩ := tiny hr
  rw [mem_interior_iff_mem_nhds,list_iff]
  filter_upwards [hw] with y hy
  let d := r • c (r,r⁻¹ • y)
  have hl : (itinerary (order ι) d).length = Fintype.card ι := by simp [itinerary,order]
  exact ⟨_,List.length_pos_iff.mp (hl.symm ▸ Fintype.card_pos),hl.le,hy.2⟩

end Switching.Low

