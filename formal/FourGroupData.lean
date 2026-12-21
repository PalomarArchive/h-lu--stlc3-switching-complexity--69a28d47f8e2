module
public import MCSSStatementBase

public import FourGroups

@[expose] public section

/-! Positivity and parity exclude empty groups in the only case
where an even-budget extremum can be attained. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

namespace Parts
variable {G : Parts}

structure Valid (G : Parts) (N : ℕ) : Prop where
  active : G.active
  balanced : G.up.sum = G.down.sum
  count : G.up.length+G.down.length+G.mixed.length = N
  odd : G.mixed.length%2 = 1
  even : Even N

abbrev A (G : Parts) := (G.up.length:ℝ)
abbrev B (G : Parts) := (G.down.length:ℝ)
abbrev M (G : Parts) := (G.mixed.length:ℝ)
abbrev R₀ (G : Parts) := capacity G.A G.B

theorem valid (he : Even w.length) (hs : d.1.2 ≠ (last d w).1.2)
    (h : High d w 0) (hx : X (d::w) 0 = 0) (hy : Y (d::w) 0 = 0) :
    (tally d w 0).Valid w.length := by
  obtain ⟨hc,hp⟩ := counts d w 0
  rw [ite_eq_right hs] at hp
  obtain ⟨hg,_,_,ht⟩ := tally_sums h hx
  simp only [L,mul_zero,neg_zero,zero_add,diff] at ht
  exact ⟨hg,by linarith only [ht,hy],hc,hp,he⟩

theorem Valid.distance (g : G.Valid N) : 1 ≤ |G.A-G.B| := by
  have hc := g.count
  have ho := g.odd
  obtain ⟨k,hk⟩ := g.even
  have h : G.down.length+1 ≤ G.up.length ∨ G.up.length+1 ≤ G.down.length := by omega
  rw [le_abs]
  rcases h with h|h
  · left
    have hh : G.B+1 ≤ G.A := by exact_mod_cast h
    linarith only [hh]
  right
  have hh : G.A+1 ≤ G.B := by exact_mod_cast h
  linarith only [hh]

theorem Valid.nonempty (g : G.Valid N) :
    G.up ≠ [] ∧ G.down ≠ [] ∧ G.mixed ≠ [] := by
  have hd := g.distance
  have he := g.balanced
  have ho := g.odd
  have hu : G.up ≠ [] := by
    intro h
    by_cases h' : G.down = []
    · norm_num [A,B,h,h'] at hd
    have hp := List.sum_pos _ g.active.2.1 h'
    rw [h,List.sum_nil] at he
    exact hp.ne he
  refine ⟨hu,?_,?_⟩
  · intro h
    rw [h,List.sum_nil] at he
    exact (List.sum_pos _ g.active.1 hu).ne' he
  intro h
  simp [h] at ho

theorem Valid.positive (g : G.Valid N) :
    0 < G.A ∧ 0 < G.B ∧ 0 < G.M ∧ 0 < G.R₀ ∧ 0 < G.mass := by
  obtain ⟨hu,hd,hm⟩ := g.nonempty
  have ha : 0 < G.A := Nat.cast_pos.mpr (List.length_pos_iff.mpr hu)
  have hb : 0 < G.B := Nat.cast_pos.mpr (List.length_pos_iff.mpr hd)
  exact ⟨ha,hb,Nat.cast_pos.mpr (List.length_pos_iff.mpr hm),capacity_pos ha hb,
    add_pos (add_pos (List.sum_pos _ g.active.1 hu) (List.sum_pos _ g.active.2.1 hd))
      (List.sum_pos _ g.active.2.2 hm)⟩

theorem Valid.budget (g : G.Valid N) :
    G.M+G.R₀ ≤ effective N ∧
    (G.M+G.R₀ = effective N ↔ G.M = 1 ∧ |G.A-G.B| = 1) := by
  obtain ⟨ha,hb,_⟩ := g.positive
  have hm : 1 ≤ G.M := by exact_mod_cast List.length_pos_iff.mpr g.nonempty.2.2
  have he : G.A+G.B+G.M = N := by exact_mod_cast g.count
  exact groups ha hb g.distance hm he

end Parts

end Groups

end Switching.Four
