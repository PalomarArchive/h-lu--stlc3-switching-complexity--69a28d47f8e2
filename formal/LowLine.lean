module
public import MCSSStatementBase

public import LowFlow
public import LowPointed

@[expose] public section

/-! One-dimensional sign obstruction, interval coverage and a genuine two-piece bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal


lemma sign_right {g : ℝ → ℝ} {v : ℝ} (hg : HasDerivAt g v 0) (h₀ : g 0 = 0)
    (hv : 0 < v) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t := by
  filter_upwards [pos_right,hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hv)] with t ht he
  simp only [zero_add,h₀,sub_zero,smul_eq_mul] at he
  exact pos_of_mul_pos_right he (inv_pos.mpr ht).le

lemma neg_right {g : ℝ → ℝ} {v : ℝ} (hg : HasDerivAt g v 0) (h₀ : g 0 = 0)
    (hv : v < 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 0 := by
  simpa using sign_right hg.neg (by simp [h₀]) (neg_pos.mpr hv)

lemma lower_range {P : ℝ → Prop} {g : ℝ → ℝ} (h₀ : g 0 = 0)
    (hc : ∀ᶠ t in 𝓝 0, ContinuousAt g t)
    (hp : ∀ᶠ t in 𝓝[>] 0, P (g t)) (hn : ∃ᶠ t in 𝓝[>] 0, g t < 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), y < 0 → P y := by
  obtain ⟨δ,hδ,he⟩ := nr (hc.and (eventually_nhdsWithin_iff.mp hp))
  obtain ⟨t,hg,ht,ht'⟩ := (hn.and_eventually (pos_right.and (small (gt_mem_nhds hδ)))).exists
  have hb (u : ℝ) (hu : u ∈ Icc 0 t) : ‖u‖ ≤ δ := by
    rw [Real.norm_of_nonneg hu.1]
    exact hu.2.trans ht'.le
  have hcon : ContinuousOn g (Icc 0 t) := fun u hu =>
    (he u (hb u hu)).1.continuousWithinAt
  filter_upwards [lt_mem_nhds hg] with y hy hy'
  obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc' ht.le hcon
    (show y ∈ Icc (g t) (g 0) from ⟨le_of_lt hy,by rw [h₀]; exact hy'.le⟩)
  exact (he u (hb u hu)).2 (lt_of_le_of_ne hu.1 fun hz =>
    hy'.ne (hz ▸ h₀))

lemma both_sides {P : ℝ → Prop} (h₀ : P 0)
    (hl : ∀ᶠ x in 𝓝 (0:ℝ), x < 0 → P x) (hr : ∀ᶠ x in 𝓝 (0:ℝ), 0 < x → P x) :
    ∀ᶠ x in 𝓝 (0:ℝ), P x := by
  filter_upwards [hl,hr] with x hx hx'
  rcases lt_trichotomy x 0 with h|rfl|h
  · exact hx h
  · exact h₀
  · exact hx' h

variable {ι : Type} {V : Fields ι ℝ} {T : ℝ}

theorem line_signs [Finite ι] (hV : Regular V) (h : STLC V) :
    (∃ i, V i 0 < 0) ∧ ∃ i, 0 < V i 0 := by
  let L := ContinuousLinearMap.id ℝ ℝ
  have hl : L ≠ 0 := fun e => one_ne_zero (DFunLike.congr_fun e 1 : (1:ℝ) = 0)
  constructor
  · by_contra! hn
    exact h.not_pointed hV L hl fun i hi => lt_of_le_of_ne (hn i) hi.symm
  · by_contra! hn
    exact h.not_pointed hV (-L) (neg_ne_zero.mpr hl)
      fun i hi => neg_pos.mpr (lt_of_le_of_ne (hn i) hi)

lemma one_piece (hV : Regular V) (hT : 0 < T) (i : ι) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Short V T 1 (flow (V i) (t,0)) := by
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [pos_right,small (gt_mem_nhds hT),small
    (ht.eventually (flow_forward (hV i)))] with t hp he ha
  obtain ⟨s,hs⟩ := ha hp
  exact ⟨single s,le_rfl,by rw [single_time,hs]; exact he⟩

theorem line [Finite ι] (hV : Regular V) (h : STLC V) : Covers V 2 := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := line_signs hV h
  intro T hT
  have hc (l : ι) : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (fun s => flow (V l) (s,0)) t :=
    ((flow_analytic (hV l)).comp (f := fun s : ℝ => (s,(0:ℝ))) (x := 0)
      (analyticAt_id.prod analyticAt_const)).eventually_analyticAt.mono fun _ he => he.continuousAt
  apply positive_cover hV i (k := 1) hT
  apply both_sides (Short.zero (half_pos hT))
  · exact lower_range (flow_zero (hV i)) (hc i) (one_piece hV (half_pos hT) i)
      (neg_right (flow_initial (hV i)) (flow_zero (hV i)) hi).frequently
  · have hl := lower_range (P := fun y => Short V (T/2) 1 (-y))
      (g := fun t => -flow (V j) (t,0)) (neg_eq_zero.mpr (flow_zero (hV j)))
      ((hc j).mono fun _ h' => h'.neg)
      (by simpa using one_piece hV (half_pos hT) j)
      (neg_right (flow_initial (hV j)).neg (neg_eq_zero.mpr (flow_zero (hV j)))
        (neg_lt_zero.mpr hj)).frequently
    have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    simpa using hn.eventually hl

end Switching.Low

