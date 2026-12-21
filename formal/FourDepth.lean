module
public import MCSSStatementBase

public import FourOptimum

@[expose] public section

/-! Sharp negative depth at fixed duration and the exact open
interval on the negative axis for a strict time budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


def depth (N : ℕ) (t : ℝ) := t^5-t^3/(D N)^2

theorem depth_eq (N : ℕ) (t : ℝ) : depth N t = t^3*(t^2-1/(D N)^2) := by
  unfold depth
  ring

theorem depth_strict (ht : 0 < t) (ht' : t < T) (h : 0 < depth N t) :
    depth N t < depth N T := by
  rw [depth_eq] at h ⊢
  rw [depth_eq N T]
  have hp := pos_of_mul_pos_right h (pow_pos ht 3).le
  apply (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht' ht.le (by decide : 3 ≠ 0)) hp).trans_le
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (pow_le_pow_left₀ ht.le ht'.le 2) le_rfl) (pow_pos (ht.trans ht') 3).le

theorem duration_depth (h : Physical.Path field w 0 (0,0,z)) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) (hz : z < 0) :
    1 ≤ N ∧ 1 < D N*duration w ∧ -z ≤ depth N (duration w) := by
  obtain ⟨hp,hx,hy,he⟩ := horizontal_return h
  have hn := (change_lower hp hne hx hl).1
  have ht := duration_pos hp hne
  have hd := D_ge_one hn
  have hr := bound_one_or_more hn hp hne hl hx hy
  have h₀ : 1 < D N*duration w := by
    by_contra! hh
    have ha : (D N*duration w)^2 ≤ 1 := pow_le_one₀ (by positivity) hh
    linarith only [hz,he,hr,mul_le_of_le_one_left (cost_nonneg hp 0) ha]
  refine ⟨hn,h₀,?_⟩
  have h₁ : 0 ≤ (D N*duration w)^2-1 :=
    sub_nonneg.mpr (one_le_pow₀ h₀.le)
  have h₂ := mul_le_mul_of_nonneg_left (gain_le hp hy) h₁
  have h₃ : (D N*duration w)^2*depth N (duration w) =
      ((D N*duration w)^2-1)*(duration w)^5 := by
    unfold depth
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (D N*duration w)^2 by positivity)
  rw [h₃,← he]
  linarith only [hr,h₂]

theorem realize_depth (hn : 1 ≤ N) (ht : 0 < t) :
    ∃ w : Word, w ≠ [] ∧ Physical.changes w ≤ N ∧ duration w = t ∧
      Physical.Path field w 0 (0,0,-depth N t) := by
  obtain ⟨w,hw⟩ := has_perfect hn
  obtain ⟨hp,h₁,h₂⟩ := hw.path ht
  rw [depth,neg_sub]
  exact ⟨_,by simpa [scale] using hw.ne,h₂,h₁,hp⟩

theorem negative_iff (hT : 0 < T) (hz : z < 0) :
    (0,0,z) ∈ Physical.reach field T N ↔ 1 ≤ N ∧ -z < depth N T := by
  constructor
  · rintro ⟨w,hne,hl,ht,hp⟩
    rw [Physical.four_time] at ht
    obtain ⟨hn,_,hh⟩ := duration_depth hp hne hl hz
    have ht₀ := duration_pos (horizontal_return hp).1 hne
    exact ⟨hn,hh.trans_lt (depth_strict ht₀ ht ((neg_pos.mpr hz).trans_le hh))⟩
  rintro ⟨hn,hh⟩
  have hc : Continuous (depth N) := by unfold depth; fun_prop
  have h₀ : depth N 0 = 0 := by simp [depth]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le hc.continuousOn
    (show -z ∈ Icc (depth N 0) (depth N T) by rw [h₀]; exact ⟨(neg_pos.mpr hz).le,hh.le⟩)
  have ht₀ : 0 < t := ht.1.lt_of_ne fun h => by rw [← h,h₀] at he; linarith
  have ht₁ : t < T := ht.2.lt_of_ne fun h => by rw [h] at he; linarith
  obtain ⟨w,hne,hc',hw,hp⟩ := realize_depth hn ht₀
  rw [he,neg_neg] at hp
  exact ⟨w,hne,hc',by rw [Physical.four_time,hw]; exact ht₁,hp⟩

end Switching.Four
