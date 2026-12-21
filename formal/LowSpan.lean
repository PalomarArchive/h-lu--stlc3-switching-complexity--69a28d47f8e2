module
public import MCSSStatementBase

public import LowBalance

@[expose] public section

/-! Use each indexed field once in a fixed order. Signed parameters are used for differentiation only. An open set of strictly positive durations gives a neighborhood of zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} [Fintype ι] [CompleteSpace E]

def endpoint (V : Fields ι E) : List ι → (ι → ℝ) → E
  | [], _ => 0
  | i :: w, d => flow (V i) (d i,endpoint V w d)

def spent : List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | i :: w, d => d i + spent w d

omit [Fintype ι] in
lemma spent_cont (w : List ι) : Continuous (spent w) ∧ spent w 0 = 0 := by
  induction w with
  | nil => exact ⟨continuous_const,rfl⟩
  | cons i w ih => exact ⟨(continuous_apply i).add ih.1,by simp [spent,ih.2]⟩

theorem endpoint_analytic (hV : Regular V) (w : List ι) :
    AnalyticAt ℝ (endpoint V w) 0 ∧ endpoint V w 0 = 0 := by
  induction w with
  | nil => exact ⟨analyticAt_const,rfl⟩
  | cons i w ih =>
    let B : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine ⟨(flow_analytic (hV i)).comp_of_eq ((B.analyticAt _).prod ih.1)
      (Prod.ext rfl ih.2),?_⟩
    rw [endpoint,ih.2]
    exact flow_zero (hV i)

lemma endpoint_differential (hV : Regular V) (w : List ι) (a : ι → ℝ) :
    fderiv ℝ (endpoint V w) 0 a = (w.map (fun i => a i • V i 0)).sum := by
  induction w with
  | nil =>
    have h : endpoint V [] = fun _ => 0 := rfl
    simp [h]
  | cons i w ih =>
    let B : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    obtain ⟨hh,h₀⟩ := endpoint_analytic hV w
    have hf : HasFDerivAt (flow (V i)) (fderiv ℝ (flow (V i)) 0)
        (B 0,endpoint V w 0) := by
      rw [map_zero,h₀]
      exact (flow_analytic (hV i)).differentiableAt.hasFDerivAt
    have hd := hf.comp 0 (B.hasFDerivAt.prodMk hh.differentiableAt.hasFDerivAt)
    have he := DFunLike.congr_fun hd.fderiv a
    change fderiv ℝ (endpoint V (i::w)) 0 a =
      fderiv ℝ (flow (V i)) 0 (a i, fderiv ℝ (endpoint V w) 0 a) at he
    rw [he,flow_tangent (hV i),ih]
    rfl

theorem endpoint_trip (hV : Regular V) (w : List ι) :
    ∀ᶠ d in 𝓝 (0:ι → ℝ), d ∈ orthant ι →
      ∃ v : Trip V 0 (endpoint V w d), v.len = w.length ∧ v.time = spent w d := by
  induction w with
  | nil => exact Eventually.of_forall fun _ _ => ⟨.nil _,rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨hh,h₀⟩ := endpoint_analytic hV w
    have ht : Tendsto (fun d => (d i,endpoint V w d)) (𝓝 (0:ι → ℝ)) (𝓝 0) := by
      have he := ((continuous_apply i).tendsto (0:ι → ℝ)).prodMk_nhds hh.continuousAt.tendsto
      rw [h₀] at he
      exact he
    filter_upwards [ih,ht.eventually (flow_forward (hV i))] with d hd hs hp
    obtain ⟨v,hl,hv⟩ := hd hp
    obtain ⟨s,h⟩ := hs (hp i)
    obtain ⟨u,hu,h'⟩ := v.append (single (V := V) (i := i) s)
    refine ⟨u,hu.trans ?_,h'.trans ?_⟩
    · simp [hl]
    · simp only [single_time,h,hv,spent,add_comm]

theorem Spans.covers [FiniteDimensional ℝ E] [Nonempty ι] (h : Spans V)
    (hV : Regular V) : Covers V (Fintype.card ι) := by
  classical
  let w := (Finset.univ : Finset ι).toList
  let G := endpoint V w
  let A := fderiv ℝ G 0
  have hA (a : ι → ℝ) : A a = ∑ i, a i • V i 0 := by
    rw [show A a = _ from endpoint_differential hV w a,
      ← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  obtain ⟨hr,a,ha,he⟩ := balance h A hA
  obtain ⟨hg,h₀⟩ := endpoint_analytic hV w
  intro T hT
  have ht : ∀ᶠ d in 𝓝 (0:ι → ℝ), spent w d < T :=
    (spent_cont w).1.continuousAt.eventually (gt_mem_nhds (by rwa [(spent_cont w).2]))
  rw [mem_interior_iff_mem_nhds]
  apply mem_of_superset (positive_image hg.hasStrictFDerivAt h₀ hr ha he
    ((endpoint_trip hV w).and ht))
  rintro _ ⟨d,⟨⟨hd,hd'⟩,hp⟩,rfl⟩
  obtain ⟨v,hl,hv⟩ := hd hp
  rw [show w.length = Fintype.card ι from Finset.length_toList _] at hl
  exact ⟨v,hl.symm ▸ Fintype.card_pos,hl.le,hv.trans_lt hd'⟩

end Switching.Low

