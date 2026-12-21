module
public import MCSSStatementBase

public import LowPlane
public import LowCounts
public import PhysicalMinimum

@[expose] public section

/-! Uniform positive times, arbitrary localization, and the least dimension, in a single reachability model for all dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ} {N k : ℕ}
  {w : List (ι × ℝ)}

theorem Covers.localized [Finite ι] (h : Covers V k) (hV : Regular V)
    (hT : 0 < T) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ r > (0:ℝ), ∀ b ∈ ball (0:E) r, ∃ w : Trip V 0 b, 0 < w.len ∧ w.len ≤ k ∧
      0 < w.time ∧ w.time < T ∧ w.On (· ∈ U) := by
  obtain ⟨s,hs,ht,hu⟩ := tiny ((small (gt_mem_nhds hT)).and (hV.locality hU))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h s hs))
  refine ⟨r,hr,fun b hb => ?_⟩
  obtain ⟨w,hp,hk,hw⟩ := hh hb
  exact ⟨w,hp,hk,w.positive hp,hw.trans ht,hu _ w hw⟩

theorem Covers.list_ball (h : Covers V k) (hT : 0 < T) :
    ∃ r > (0:ℝ), ∀ b ∈ ball (0:E) r, ∃ w, w ≠ [] ∧ w.length ≤ k ∧
      0 < Physical.duration w ∧ Physical.duration w < T ∧ Path V w 0 b := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h T hT))
  refine ⟨r,hr,fun b hb => ?_⟩
  obtain ⟨u,hp,hk,hu⟩ := hh hb
  obtain ⟨w,hw,hl,ht⟩ := u.list
  exact ⟨w,List.length_pos_iff.mp (by omega),hl.trans_le hk,
    by rw [ht]; exact u.positive hp,ht.trans_lt hu,hw⟩

def Uniform (V : Fields ι E) [DecidableEq ι] : Prop :=
  ∃ N : ℕ, ∀ T > (0:ℝ), (0:E) ∈ interior (reach V T N)

theorem Covers.switches [DecidableEq ι] (h : Covers V k) (hk : 0 < k) :
    ∀ T > (0:ℝ), (0:E) ∈ interior (reach V T (k-1)) := by
  simpa only [reach_eq,Nat.sub_add_cancel hk] using (show ∀ T > (0:ℝ),
    (0:E) ∈ interior (reachable V T k) from h)

theorem physical_uniform [DecidableEq ι] {V : Fields ι State} :
    Uniform V ↔ Physical.uniform V := by
  simp only [Uniform,Physical.uniform,reach_eq,physical_pieces]

section
variable [Fintype ι] [FiniteDimensional ℝ E]

theorem C1_lists [DecidableEq ι] (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (F : Fields ι E) (hF : ∀ i, AnalyticAt ℝ (F i) 0)
    (h : ∀ T > (0:ℝ), (0:E) ∈ interior (⋃ N, reach F T N)) :
    ∀ T > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∃ w : List (ι × ℝ),
      w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧
      Physical.changes w ≤ max 5 (Fintype.card ι) - 1 ∧ (∀ p ∈ w, 0 < p.2) ∧
      0 < Physical.duration w ∧ Physical.duration w < T ∧ Path F w 0 x := by
  have hs : STLC F := fun T ht => by rw [all_reach]; exact h T ht
  have hc : Covers F (max 5 (Fintype.card ι)) := proposition_C1 hn F hF hs
  intro T hT
  obtain ⟨r,hr,hh⟩ := hc.list_ball hT
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨w,hne,hl,hp,hw,ha⟩ := hh x hx
  have he := Physical.changes_le _ hne
  exact ⟨w,hne,hl,by omega,ha.positive,hp,hw,ha⟩

theorem C1_return (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (F : Fields ι E) (hF : ∀ i, AnalyticAt ℝ (F i) 0) (h : STLC F) (hT : 0 < T) :
    ∃ w : List (ι × ℝ), w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧
      (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧
      Path F w 0 0 := by
  have hc : Covers F (max 5 (Fintype.card ι)) := proposition_C1 hn F hF h
  obtain ⟨r,hr,hh⟩ := hc.list_ball hT
  obtain ⟨w,hne,hl,hp,hw,ha⟩ := hh _ (mem_ball_self hr)
  exact ⟨w,hne,hl,ha.positive,hp,hw,ha⟩

omit [Fintype ι] [FiniteDimensional ℝ E] in
lemma trivial_dimension [Subsingleton E] (h : STLC V) : Covers V 1 := by
  obtain ⟨i⟩ := nonempty_labels h
  intro T hT
  rw [mem_interior_iff_mem_nhds]
  apply Eventually.of_forall
  intro b
  let s : Arc (V i) 0 b :=
    ⟨T/2,half_pos hT,fun _ => 0,rfl,Subsingleton.elim _ _,fun u _ => by
      rw [Subsingleton.elim (V i 0) 0]
      exact (hasDerivAt_const u (0:E)).hasDerivWithinAt⟩
  exact ⟨single s,Nat.zero_lt_one,le_rfl,(single_time s).trans_lt (half_lt_self hT)⟩

theorem dimension_lower [DecidableEq ι] (hV : Regular V) (h : STLC V)
    (hu : ¬Uniform V) : 3 ≤ Module.finrank ℝ E := by
  by_contra! hn
  by_cases hz : Module.finrank ℝ E = 0
  · have := Module.finrank_zero_iff.mp hz
    exact hu ⟨_,(trivial_dimension h).switches Nat.zero_lt_one⟩
  have hc : Covers V (max 5 (Fintype.card ι)) := proposition_C1 (by omega) V hV h
  exact hu ⟨_,hc.switches (by omega)⟩

theorem at_least_two [Nontrivial E] (hV : Regular V) (h : STLC V) :
    2 ≤ Fintype.card ι := by
  by_contra! hn
  have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card ι ≤ 1 by omega)
  obtain ⟨i⟩ := nonempty_labels h
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have hh : ∃ y : E, y ≠ 0 ∧ (V i 0 ≠ 0 → y = V i 0) := by
    by_cases he : V i 0 = 0
    · exact ⟨x,hx,fun h' => False.elim (h' he)⟩
    exact ⟨_,he,fun _ => rfl⟩
  obtain ⟨y,hy,hp⟩ := hh
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_point hy.symm
  rw [map_zero] at hL
  apply h.not_pointed hV L
  · intro h₀
    simp [h₀] at hL
  intro j hj
  rw [Subsingleton.elim j i] at hj ⊢
  rwa [← hp hj]

end

def FailsIn (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : Fields ι E),
    Module.finrank ℝ E = n ∧ Regular V ∧ STLC V ∧ ¬Uniform V

theorem least_dimension : IsLeast {n | FailsIn n} 3 := by
  constructor
  · refine ⟨State,inferInstance,inferInstance,inferInstance,Bool,inferInstance,inferInstance,
      Two.Affine.fields,by norm_num [State,Module.finrank_prod],?_,?_,?_⟩
    · exact fun i => Physical.affine.1.analytic i _
    · exact physical_stlc.mpr Physical.affine.1.stlc
    exact fun h => Physical.affine.1.negative (physical_uniform.mp h)
  rintro n ⟨E,hE,hR,hD,ι,hι,hdec,V,rfl,hV,h,hu⟩
  exact dimension_lower hV h hu

end Switching.Low

