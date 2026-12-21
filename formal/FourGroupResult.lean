module
public import MCSSStatementBase

public import FourGroupUpper
public import FourCollapse
public import FourSlices
public import FourTriangles
public import FourRankSmall
public import FourOptimum

@[expose] public section

/-! Appendix A on the true changes-of-mode budget. This route uses
the three turn groups, followed by the rank arguments for the two
signed maps and for the balanced saw. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

theorem ratio (hn : 1 ≤ N) (hw : Positive w) (hne : w ≠ [])
    (hl : w.length ≤ N+1) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 := by
  by_cases he : Even N
  · by_cases hh : N = 2
    · subst N
      simpa [D,he,effective_two] using small_ratio hw hne hl hx hy
    have h₀ := he
    obtain ⟨k,hk⟩ := h₀
    exact (even_bound (by omega) he hw hne hl hx hy).1
  rw [D,ite_eq_right he]
  exact (ratio_from_price (Nat.cast_pos.mpr hn) (duration_pos hw hne)
    (length_lower hw hne hx hl).2 (gain_le hw hy)).1

theorem ratio_changes (hn : 1 ≤ N) (hw : Positive w) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 := by
  obtain ⟨v,hv,hne',he,ht,hx',hy',hc,hg⟩ := compress hw hne
  rw [hg,ht,hc]
  exact ratio hn hv hne' (he.le.trans (Nat.succ_le_succ hl)) (hx' ▸ hx) (hy' ▸ hy)

theorem maximizer (hn : 4 ≤ N) (he : Even N) (hw : Positive w) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 = (D N*duration w)^2*cost w 0 ↔
      Physical.changes w = N ∧ Shape N (collapse w) := by
  obtain ⟨hv,he',ht,hx',hy',hc,hg⟩ := collapse_spec hw hne
  have hv' : collapse w ≠ [] := List.length_pos_iff.mp (by omega)
  rw [hg,ht,hc,(even_bound hn he hv hv' (he'.le.trans (Nat.succ_le_succ hl))
    (hx' ▸ hx) (hy' ▸ hy)).2]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨d,u,hu,hl',_⟩ := h
  rw [hu,List.length_cons,hl'] at he'
  omega

theorem maximum (hn : 1 ≤ N) : IsGreatest (objectives N) (D N) := by
  have hd := D_ge_one hn
  constructor
  · obtain ⟨w,h⟩ := has_perfect hn
    have hne := h.ne
    obtain ⟨hw,hl,ht,hx,hy,hc,hg⟩ := h
    refine ⟨w,cost w 0-gain w 0,(Physical.four_path _ _ _).mpr
      ⟨hw,(chain_iff hw _ _).mpr ?_⟩,?_,ht,?_⟩
    · change run w (0,0,0) = _
      rw [account,hx,hy,zero_add]
    · exact Nat.le_of_succ_le_succ ((Physical.changes_le _ hne).trans hl)
    rw [objective_eq hw,hg,hc,one_div_one_div,Real.sqrt_sq hd.le]
  rintro r ⟨w,z,hp,hl,ht,rfl⟩
  obtain ⟨hw,hx,hy,_⟩ := horizontal_return hp
  have hne : w ≠ [] := by intro h; simp [h,duration] at ht
  have h₁ := ratio_changes hn hw hne hl hx hy
  rw [ht,mul_one] at h₁
  have hc : 0 < cost w 0 := by
    have h₂ := (change_lower hw hne hx hl).2
    rw [ht] at h₂
    have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    exact lt_of_lt_of_le (by positivity) h₂
  rw [objective_eq hw,Real.sqrt_le_iff]
  exact ⟨hd.le,(div_le_iff₀ hc).mpr h₁⟩

theorem obstruct (hn : 1 ≤ N) (hz : z < 0) (hr : (0,0,z) ∈ reach T N) :
    1/D N < T := by
  obtain ⟨w,hne,hw,hl,ht,hc⟩ := hr
  obtain ⟨hx,hy,he⟩ := endpoint ((chain_iff hw _ _).mp hc)
  have hu := ratio hn hw hne hl hx hy
  have hneg : cost w 0 < gain w 0 := sub_neg.mp (he.trans_lt hz)
  have hd := D_ge_one hn
  have hp := duration_pos hw hne
  apply lt_trans _ ht
  rw [div_lt_iff₀ hd,mul_comm]
  by_contra! hh
  have h₂ := pow_le_one₀ (mul_pos hd hp).le hh (n := 2)
  exact hneg.not_ge (hu.trans (mul_le_of_le_one_left (cost_nonneg hw 0) h₂))

theorem exact_iff (N : ℕ) (T : ℝ) :
    (0:State) ∈ interior (reach T N) ↔ 2 ≤ N ∧ 1/D N < T := by
  constructor
  · intro hi
    have hn := need_two hi
    obtain ⟨z,hz,hr⟩ := interior_axis hi
    exact ⟨hn,obstruct (by omega) hz hr⟩
  rintro ⟨hn,ht⟩
  by_cases h : N = 2
  · subst N
    apply Rank.two_open
    simpa [D,show Even 2 by decide,effective_two] using ht
  exact Rank.saw_open (by omega) ht


theorem physical_maximizer (hn : 4 ≤ N) (he : Even N)
    (h : Physical.Path field w 0 (0,0,z))
    (hl : Physical.changes w ≤ N) (ht : duration w = 1) :
    Real.sqrt ((80*(∫ t in (0:ℝ)..duration w, (track w 0 t).2.1^4)) /
      (12*(∫ t in (0:ℝ)..duration w, (track w 0 t).1^2))) = D N ↔
      Physical.changes w = N ∧ Shape N (collapse w) := by
  obtain ⟨hw,hx,hy,_⟩ := horizontal_return h
  have hne : w ≠ [] := by intro h; simp [h,duration] at ht
  have hd := D_ge_one (show 1 ≤ N by omega)
  have hc : 0 < cost w 0 := by
    have ht' := (change_lower hw hne hx hl).2
    rw [ht] at ht'
    have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity) ht'
  rw [objective_eq hw,Real.sqrt_eq_iff_eq_sq (div_nonneg (gain_nonneg hw 0) hc.le) hd.le,
    div_eq_iff hc.ne',← maximizer hn he hw hne hl hx hy,ht,mul_one]

theorem physical_iff (N : ℕ) (T : ℝ) :
    (0:State) ∈ interior (Physical.reach field T N) ↔ 2 ≤ N ∧ 1/D N < T := by
  rw [Physical.four_reach,exact_iff]

end Groups

end Switching.Four
