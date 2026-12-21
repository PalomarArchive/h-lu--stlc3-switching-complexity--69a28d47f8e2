module
public import MCSSStatementBase

public import AccessiblePatch

@[expose] public section

/-! A local accessibility argument for the comparison on page 3.
No orbit or accessibility theorem is assumed. The open patch consists
of nonempty words of total duration strictly below the prescribed time. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

variable {O : Set E}

theorem travel_mono {s t : ℝ} (h : s ≤ t) : travel V q s ⊆ travel V q t := by
  rintro x ⟨w,hl,ht⟩
  exact ⟨w,hl,ht.trans_le h⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]

theorem Patch.maximal (h : Patch V q T O P a) (ho : IsOpen O)
    (hv : ∀ x ∈ O, ∀ i, Ready (V i) x)
    (hr : ∀ x ∈ O, FullRank V x)
    (hm : ∀ n ∈ dimensions V q T O, n ≤ Module.finrank ℝ U) :
    P a ∈ interior (O ∩ travel V q T) := by
  obtain ⟨s,hs,hw⟩ := h.window
  have ha := hw.self_of_nhds.1
  apply patch_interior (S := O ∩ travel V q T) h.regular h.injective (fun i => (hv _ ha i).field) _ (hr _ ha)
    (hw.mono fun _ hh => ⟨hh.1,travel_mono hs.le hh.2⟩)
  intro i
  filter_upwards [h.regular.eventually_analyticAt,nearby_injective h.regular h.injective,
    eventually_eventually_nhds.mpr hw] with u hp hi hu
  by_contra hn
  have h' : Patch V q T O P u := ⟨hp,hi,s,hs,hu⟩
  exact (Nat.lt_irrefl _) (hm _ (h'.enlarge ho (hv _ hu.self_of_nhds.1 i) hn))

theorem open_patch [Nonempty ι] (hT : 0 < T) (hq : q ∈ O) (ho : IsOpen O)
    (hv : ∀ x ∈ O, ∀ i, Ready (V i) x)
    (hr : ∀ x ∈ O, FullRank V x) : (interior (O ∩ travel V q T)).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hb := dimensions_bdd V q T O
  have hh := dimensions_start (hv _ hq i) (ho.mem_nhds hq) hT
  obtain ⟨U,hU,hR,hD,P,a,he,h⟩ := Nat.sSup_mem hh hb
  exact ⟨_,h.maximal ho hv hr fun _ hn => (le_csSup hb hn).trans_eq he.symm⟩

theorem local_access [Finite ι] [Nonempty ι] (hV : Regular V)
    (hr : ∀ᶠ x in 𝓝 0, FullRank V x) :
    ∀ᶠ q in 𝓝 (0:E), ∀ T > (0:ℝ), ∀ O ∈ 𝓝 q, (interior (O ∩ travel V q T)).Nonempty := by
  obtain ⟨B,hB,ho,hb⟩ := _root_.mem_nhds_iff.mp
    (hr.and (eventually_all.mpr fun i => ready_near (hV i)))
  filter_upwards [ho.mem_nhds hb] with q hq T hT O hO
  obtain ⟨A,ha,ha',haq⟩ := _root_.mem_nhds_iff.mp hO
  have he := open_patch (V := V) (q := q) (O := A ∩ B) hT ⟨haq,hq⟩ (ha'.inter ho)
    (fun _ hx => (hB hx.2).2) (fun _ hx => (hB hx.2).1)
  refine he.mono (interior_mono ?_)
  exact fun _ hx => ⟨ha hx.1.1,hx.2⟩

end Switching.Access
