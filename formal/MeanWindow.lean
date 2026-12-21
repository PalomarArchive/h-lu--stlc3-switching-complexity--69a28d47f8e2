module
public import MCSSStatementBase

public import MeanCell
public import LowFlow

@[expose] public section

/-! Uniform local bounds for the two fields, independent of the
control and of the mesh. Small time is used only to keep all states
in the chart and to control accumulated errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

structure Window (V : Fields Bool E) (r M K S : ℝ) : Prop where
  radius : 0 < r
  speed : 0 < M
  coeff : 0 < K
  room : M*S < r
  clock : S ≤ r
  small : 4*K*S ≤ 1
  norm : ∀ i p, ‖p‖ ≤ r → ‖V i p‖ ≤ M
  lip : ∀ i p q, ‖p‖ ≤ r → ‖q‖ ≤ r → ‖V i p - V i q‖ ≤ K*‖p-q‖
  arc : ∀ i p, ‖p‖ ≤ r → ∀ t : ℝ, 0 < t → t ≤ S → ∃ y, ∃ l : Low.Arc (V i) p y, l.h = t

theorem window [CompleteSpace E] (hV : Regular V) :
    ∃ r M K : ℝ, ∀ᶠ S in 𝓝[>] (0:ℝ), Window V r M K S := by
  obtain ⟨M,hM,hm⟩ := bound_eventually (P := fun M x => ∀ i, ‖V i x‖ ≤ M) (l := 𝓝 0) (by
    simp only [eventually_all]
    exact fun i => (eventually_gt_atTop _).mono fun _ hi =>
      ((hV i).continuousAt.norm.eventually (gt_mem_nhds hi)).mono fun _ hh => le_of_lt hh)
  obtain ⟨L,U,hU,hL⟩ := ((hV false).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨J,W,hW,hJ⟩ := ((hV true).contDiffAt (n := 1)).exists_lipschitzOnWith
  let K := (L:ℝ)+J+1
  have hK : 0 < K := by unfold K; positivity
  have hs : ∀ᶠ p in 𝓝 (0:ℝ × E), (∀ i, ‖V i p.2‖ ≤ M) ∧ p.2 ∈ U ∧ p.2 ∈ W ∧
      ∀ i, 0 < p.1 → ∃ l : Low.Arc (V i) p.2 (Low.flow (V i) p), l.h = p.1 := by
    have ht : Tendsto (Prod.snd : ℝ × E → E) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
    exact (ht.eventually hm).and ((ht.eventually hU).and ((ht.eventually hW).and
      (eventually_all.mpr fun i => flow_forward (hV i))))
  obtain ⟨r,hr,hh⟩ := Low.box hs
  have hr' : |(0:ℝ)| ≤ r := by simpa using hr.le
  refine ⟨r,M,K,?_⟩
  filter_upwards [Two.small_mul M hr,Two.small_lt hr,Two.small_mul (4*K) zero_lt_one]
    with S ha hb hc
  refine ⟨hr,hM,hK,ha,hb.le,hc.le,fun i x hx => (hh 0 x hr' hx).1 i,?_,?_⟩
  · intro i x y hx hy
    have hx' := (hh 0 x hr' hx).2
    have hy' := (hh 0 y hr' hy).2
    cases i
    · exact (hL.norm_sub_le hx'.1 hy'.1).trans
        (mul_le_mul_of_nonneg_right (by unfold K; linarith [J.coe_nonneg]) (norm_nonneg _))
    exact (hJ.norm_sub_le hx'.2.1 hy'.2.1).trans
      (mul_le_mul_of_nonneg_right (by unfold K; linarith [L.coe_nonneg]) (norm_nonneg _))
  intro i x hx t ht ht'
  exact ⟨_,(hh t x (by rw [abs_of_pos ht]; exact ht'.trans hb.le) hx).2.2.2 i ht⟩

lemma Run.increment (h : Run V x S) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S)
    (hm : ∀ u ∈ Icc a b, ∀ i, ‖V i (x u)‖ ≤ M) :
    ‖x b-x a‖ ≤ M*(b-a) := by
  obtain ⟨u,v,_,_,_,hh⟩ := h.cells _ _ ha hab hb
  simpa only [smul_zero,add_zero,sub_zero] using
    hh 0 0 M (fun t ht => by simp only [sub_zero]; exact ⟨hm _ ht false,hm _ ht true⟩)

theorem Window.stays (H : Window V r M K S) (h : Run V x S) (hx : x 0 = 0) :
    ∀ t ∈ Icc 0 S, ‖x t‖ ≤ r := by
  have step (t : ℝ) (ht : t ∈ Icc 0 S) (hc : ∀ u ∈ Icc 0 t, ‖x u‖ ≤ r) : ‖x t‖ < r := by
    have hh := h.increment le_rfl ht.1 ht.2 fun u hu i => H.norm i _ (hc _ hu)
    rw [hx,sub_zero,sub_zero] at hh
    exact hh.trans_lt ((mul_le_mul_of_nonneg_left ht.2 H.speed.le).trans_lt H.room)
  intro t ht
  by_contra! hn
  let A := Icc 0 S ∩ (fun t => ‖x t‖) ⁻¹' Ici r
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (h.cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u,hu,hm⟩ := hA.exists_isMinOn ⟨t,ht,hn.le⟩ continuousOn_id
  have hl : ∀ v ∈ Icc 0 u, ‖x v‖ ≤ r := by
    intro v hv
    by_contra! hv'
    have hh : ‖x 0‖ ≤ r := by rw [hx,norm_zero]; exact H.radius.le
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1
      (h.cont.norm.mono (Icc_subset_Icc_right (hv.2.trans hu.1.2))) (show r ∈ Icc _ _ from
        ⟨hh,hv'.le⟩)
    have hw'' : ‖x w‖ = r := hw'
    have hwu : u ≤ w := hm (show w ∈ A from
      ⟨⟨hw.1,hw.2.trans (hv.2.trans hu.1.2)⟩,hw''.ge⟩)
    have he : v = w := le_antisymm (hv.2.trans hwu) hw.2
    exact hv'.ne (by rw [he,hw''])
  exact (step u hu.1 hl).not_ge hu.2

theorem Window.speed_bound (H : Window V r M K S) (h : Run V x S) (hx : x 0 = 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
    ‖x b-x a‖ ≤ M*(b-a) :=
  h.increment ha hab hb fun t ht i => H.norm i _ (H.stays h hx t (Icc_subset_Icc ha hb ht))

end Switching.Relax
