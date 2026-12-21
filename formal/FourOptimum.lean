module
public import MCSSStatementBase

public import FourRatioWitness

@[expose] public section

/-! Maximum in the normalized return problem. The feasible region
uses the actual changes of label. The case N=1 also optimizes the
negative height, even though it never gives interior. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


theorem bound_one_or_more (hn : 1 ≤ N) (hw : Positive w) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 := by
  rcases hn.eq_or_lt with he|he
  · subst N
    have h₁ := (change_lower hw hne hx hl).2
    norm_num [D] at h₁ ⊢
    linarith only [gain_le hw hy,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (duration w))]
  exact ratio_changes he hw hne hl hx hy

def objectives (N : ℕ) : Set ℝ :=
  {r | ∃ (w : Word) (z : ℝ), Physical.Path field w 0 (0,0,z) ∧ Physical.changes w ≤ N ∧
    duration w = 1 ∧
      r = Real.sqrt ((80*(∫ t in (0:ℝ)..duration w, (track w 0 t).2.1^4)) /
        (12*(∫ t in (0:ℝ)..duration w, (track w 0 t).1^2)))}

theorem objective_eq (hw : Positive w) :
    Real.sqrt ((80*(∫ t in (0:ℝ)..duration w, (track w 0 t).2.1^4)) /
        (12*(∫ t in (0:ℝ)..duration w, (track w 0 t).1^2))) =
      Real.sqrt (gain w 0/cost w 0) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    cost_integral hw,gain_integral hw]
  rfl

theorem optimum (hn : 1 ≤ N) : IsGreatest (objectives N) (D N) := by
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
  have h₁ := bound_one_or_more hn hw hne hl hx hy
  rw [ht,mul_one] at h₁
  have hc : 0 < cost w 0 := by
    have h₂ := (change_lower hw hne hx hl).2
    rw [ht] at h₂
    have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    exact lt_of_lt_of_le (by positivity) h₂
  rw [objective_eq hw,Real.sqrt_le_iff]
  exact ⟨hd.le,(div_le_iff₀ hc).mpr h₁⟩

end Switching.Four
