module
public import MCSSStatementBase

public import FourCompress

@[expose] public section

/-! The two separate estimates of (A.1), for raw lists and for lists
counted only by changes of mode. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


theorem length_lower (hw : Positive w) (hne : w ≠ []) (hx : X w 0 = 0)
    (hl : w.length ≤ N+1) : 0 < N ∧ duration w ^ 3/(N:ℝ)^2 ≤ cost w 0 := by
  cases w with
  | nil => contradiction
  | cons d w =>
    have hn : 0 < N := by
      cases w with
      | nil =>
        have hp := (positive_cons.mp hw).1
        rw [X,X,zero_add] at hx
        exact False.elim (mul_ne_zero (by unfold sx; cases d.1.1 <;> norm_num [sgn]) hp.ne' hx)
      | cons => simp only [List.length_cons] at hl; omega
    have hN : 0 < (N:ℝ) := by exact_mod_cast hn
    let T := duration (d::w)
    let u := T/N
    have hu : 0 ≤ u := div_nonneg (duration_nonneg hw) hN.le
    have h₁ := (credit hu hw 0).1
    rw [hx,show fee (L d 0) = 0 by simp [L,fee],
      show feeLast 0 = 0 by simp [feeLast],zero_add,add_zero] at h₁
    have hn' : (w.length:ℝ) ≤ N := by exact_mod_cast Nat.le_of_succ_le_succ hl
    have h₂ : T^3/(N:ℝ)^2 = 3*u^2*T - 2*N*u^3 := by unfold u; field_simp; ring
    have h₃ := mul_le_mul_of_nonneg_right hn' (pow_nonneg hu 3)
    refine ⟨hn,?_⟩
    change T^3/(N:ℝ)^2 ≤ _
    rw [h₂]
    unfold T
    linarith only [h₁,h₃]

theorem change_lower (hw : Positive w) (hne : w ≠ []) (hx : X w 0 = 0)
    (hl : Physical.changes w ≤ N) : 0 < N ∧ duration w ^ 3/(N:ℝ)^2 ≤ cost w 0 := by
  obtain ⟨v,hv,hv',he,ht,hx',_,hc,_⟩ := compress hw hne
  rw [ht,hc]
  exact length_lower hv hv' (hx' ▸ hx) (he.le.trans (Nat.succ_le_succ hl))

theorem horizontal_return (h : Physical.Path field w 0 (0,0,z)) :
    Positive w ∧ X w 0 = 0 ∧ Y w 0 = 0 ∧ cost w 0-gain w 0 = z := by
  obtain ⟨hp,hc⟩ := (Physical.four_path w _ _).mp h
  exact ⟨hp,endpoint ((chain_iff hp _ _).mp hc)⟩

theorem integrals (h : Physical.Path field w 0 (0,0,z)) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) :
    0 < N ∧
    duration w ^ 3/(N:ℝ)^2 ≤ 12*∫ t in (0:ℝ)..duration w, (track w 0 t).1^2 ∧
    80*(∫ t in (0:ℝ)..duration w, (track w 0 t).2.1^4) ≤ duration w ^ 5 ∧
    z = 12*(∫ t in (0:ℝ)..duration w, (track w 0 t).1^2) -
      80*(∫ t in (0:ℝ)..duration w, (track w 0 t).2.1^4) := by
  obtain ⟨hp,hx,hy,hz⟩ := horizontal_return h
  obtain ⟨hn,hc⟩ := change_lower hp hne hx hl
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    cost_integral hp,gain_integral hp]
  exact ⟨hn,hc,gain_le hp hy,hz.symm⟩

end Switching.Four
