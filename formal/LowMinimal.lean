module
public import MCSSStatementBase

public import LowGermCount
public import LocalUnique

@[expose] public section

/-! Minimality in the general definition of Section 1. Constant germs
suffice here. A single field has exactly one local forward orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {f : E → E} {a b : E}

lemma one_segment (w : Trip (fun _ : ι => f) a b) (hw : 0 < w.len) :
    Segment f w.time a b := by
  induction w with
  | nil => simp [Trip.len] at hw
  | cons i s w ih =>
    rcases Nat.eq_zero_or_pos w.len with h|h
    · cases w with
      | nil => simpa only [Trip.time,add_zero] using s.seg rfl
      | cons => simp [Trip.len] at h
    exact (s.seg rfl).join (ih h)

theorem one_curve [CompleteSpace E] (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      all (fun _ : Unit => f) T = (fun t => flow f (t,0)) '' Ioo 0 T := by
  obtain ⟨r,hr,he⟩ := box ((flow_forward hf).and (unique_near hf))
  have hv (t : ℝ) (ht : 0 < t) (hu : t < r) :=
    he t 0 (by rw [abs_of_pos ht]; exact hu.le) (by simpa using hr.le)
  filter_upwards [small (gt_mem_nhds hr)] with T hT
  ext b
  constructor
  · rintro ⟨w,hn,ht⟩
    have hp := w.positive hn
    obtain ⟨s,hs⟩ := (hv _ hp (ht.trans hT)).1 hp
    exact ⟨_,⟨hp,ht⟩,(hv _ hp (ht.trans hT)).2 _ _ (s.seg hs) (one_segment w hn)⟩
  rintro ⟨t,⟨hp,ht⟩,rfl⟩
  obtain ⟨s,hs⟩ := (hv _ hp (ht.trans hT)).1 hp
  exact ⟨single (V := fun _ : Unit => f) (i := ()) s,Nat.zero_lt_one,
    (single_time (V := fun _ : Unit => f) (i := ()) s).trans_lt (hs.trans_lt ht)⟩

theorem constant_spans [Finite ι] (hV : Regular V) (hs : STLC V)
    (hc : ∀ i, ∀ᶠ x in 𝓝 0, V i x = V i 0) : Spans V := by
  intro L hn
  by_contra! he
  obtain ⟨T,hT,h⟩ := tiny (hV.locality (eventually_all.mpr hc))
  have hn' : ∃ x, L x < 0 := by
    by_contra! h'
    exact hn (ContinuousLinearMap.ext fun x => le_antisymm
      (by simpa using h' (-x)) (h' _))
  obtain ⟨x,hx⟩ := hn'
  have hx' : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0
  obtain ⟨r,hr,w,_,hw⟩ := tiny (small (hx'.eventually
    (mem_interior_iff_mem_nhds.mp (hs T hT))))
  have hdev := (w.deviation L (D := 0) (c := 0) le_rfl
    ((h _ w hw).mono fun q hq i => by simp [hq i,he i])).2
  simp only [map_zero,sub_zero,zero_mul,map_smul,smul_eq_mul] at hdev
  exact (mul_neg_of_pos_of_neg hr hx).not_ge hdev

theorem constant_bound [Fintype ι] [FiniteDimensional ℝ E] (hV : Regular V) (hs : STLC V)
    (hc : ∀ i, ∀ᶠ x in 𝓝 0, V i x = V i 0) :
    Covers V (Fintype.card ι) := by
  have := nonempty_labels hs
  exact (constant_spans hV hs hc).covers hV

theorem two_germs [Finite ι] [FiniteDimensional ℝ E] [Nontrivial E]
    (hV : Regular V) (hs : STLC V) : 2 ≤ (range (germs V)).ncard := by
  classical
  let G := germs V
  let _ := (finite_range G).fintype
  obtain ⟨ρ,he⟩ := germ_representatives V
  let W : Fields (range G) E := fun j => V (ρ j)
  have hw : Regular W := fun i => hV (ρ i)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact at_least_two hw (hs.relabel hV (rangeFactorization G) he)

theorem minimal_failure [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    (hV : Regular V) (hs : STLC V) (hu : ¬Uniform V) :
    3 ≤ Module.finrank ℝ E ∧ 2 ≤ (range (germs V)).ncard ∧
      ∃ i, ¬∀ᶠ x in 𝓝 0, V i x = V i 0 := by
  have hn := dimension_lower hV hs hu
  have : Nontrivial E := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ E by omega)
  refine ⟨hn,two_germs hV hs,?_⟩
  by_contra he
  have hc (i : ι) : ∀ᶠ x in 𝓝 0, V i x = V i 0 := by
    by_contra hi
    exact he ⟨i,hi⟩
  have := nonempty_labels hs
  exact hu ⟨_,(constant_bound hV hs hc).switches Fintype.card_pos⟩

end Switching.Low
