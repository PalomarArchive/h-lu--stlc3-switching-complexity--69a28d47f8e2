module
public import MCSSStatementBase

public import LiveCount

@[expose] public section

/-! Summing a supporting line at a common slope avoids an artificial
partition of the kept arcs. The number on the right may be any real
upper bound on the relevant count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem Kind.tangent (i : Kind) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (i.j:ℝ)*t^i.power*x ≤ x^i.j+(i.power:ℝ)*t^i.j := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [zero_pow (kind_pos i).ne',zero_pow (by unfold Kind.j; omega : i.j ≠ 0)]
    simp [pow_nonneg hx]
  have h₁ : -2 ≤ x/t-1 := by linarith only [div_nonneg hx h.le]
  have h₂ := mul_le_mul_of_nonneg_right (one_add_mul_le_pow h₁ i.j) (pow_pos h i.j).le
  rw [show 1+(x/t-1) = x/t by ring,← mul_pow,div_mul_cancel₀ _ h.ne'] at h₂
  have h₃ : (x/t)*t^i.j = t^i.power*x := by
    rw [j,pow_succ,mul_comm (t^i.power),← mul_assoc,div_mul_cancel₀ _ h.ne',mul_comm]
  have h₄ : (i.j:ℝ) = (i.power:ℝ)+1 := by simp [j]
  rw [h₄] at h₂ ⊢
  linarith only [h₂,h₃,congrArg (fun y => (i.power:ℝ)*y) h₃]

theorem Leg.tangent (v : Leg F u a b) (i : Kind) (ht : 0 ≤ t) (he : 0 < ε) (L : ℝ) :
    (i.j:ℝ)*t^i.power*(wt u*v.integral (lowMoment i L)-ε*v.h) -
      (i.power:ℝ)*t^i.j*(liveCharge u:ℝ) ≤ (v.kept i L ε)^i.j := by
  by_cases h : liveCharge u = 1
  · rw [h,Nat.cast_one,mul_one,sub_le_iff_le_add]
    exact (mul_le_mul_of_nonneg_left (v.kept_ge i L ε) (by positivity)).trans
      (i.tangent (v.kept_nonneg i L ε) ht)
  have h₁ : u = -1 ∧ liveCharge u = 0 := by
    have hu : u = -1 := by by_contra he'; simp [liveCharge,he'] at h
    exact ⟨hu,by simp [liveCharge,hu]⟩
  rw [h₁.2,Nat.cast_zero,mul_zero,sub_zero,show wt u = 0 by rw [h₁.1]; norm_num [wt],zero_mul]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (mul_pos he v.pos).le)).trans
    (pow_nonneg (v.kept_nonneg _ _ _) _)

namespace Jet
variable (A : Jet J)

theorem tangent_total (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b : State} (w : Trip F i.allows a b),
      w.On (Regime J J.cap L) → w.time ≤ 2*L → ∀ t : ℝ, 0 ≤ t →
      (1-ε)*A.K i*L^2*((i.j:ℝ)*t^i.power*(w.mass i L-ε*w.time)-
        (i.power:ℝ)*t^i.j*(w.liveCount:ℝ)) ≤ A.β*w.energy+ε*w.time*L^(2*k) := by
  filter_upwards [A.leg_cost i he he'] with L hl a b w hw ht t hp
  induction w with
  | nil x =>
    simp [Trip.liveCount,Trip.mass,Trip.energy,Trip.active,Trip.total,Trip.time]
  | @cons a b c u hu v w ih =>
    rw [Trip.On] at hw
    rw [Trip.time] at ht
    have hv : ShortLeg J L v := ⟨i.pc hu,hw.1,by linarith only [ht,w.nonneg]⟩
    have h₁ := ih hw.2 (by linarith only [ht,v.pos])
    have h₂ := (mul_le_mul_of_nonneg_left (v.tangent i hp he L)
      (show 0 ≤ (1-ε)*A.K i*L^2 from mul_nonneg
        (mul_nonneg (sub_nonneg.mpr he'.le) (A.Kpos i).le) (sq_nonneg _))).trans (hl hv hu)
    rw [Trip.liveCount,Nat.cast_add,Trip.time,Trip.mass,Trip.active_cons,
      Trip.energy,Trip.active_cons]
    unfold Trip.mass Trip.energy at h₁
    linarith only [h₁,h₂]

theorem aggregate (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.liveCount:ℝ) ≤ Q →
      (1-ε)*A.K i*L^2*(max 0 (w.mass i L-ε*w.time))^i.j ≤
        Q^i.power*(A.β*w.energy+ε*w.time*L^(2*k)) := by
  filter_upwards [A.tangent_total i he he'] with L hl z w hw Q hQ hn
  have hL := hw.pos
  have ht := w.nonneg
  have hβ := A.βpos
  have hK := A.Kpos i
  have hE := w.en_nonneg hw.pc
  rcases le_total (w.mass i L-ε*w.time) 0 with h|h
  · rw [max_eq_left h,zero_pow (by unfold Kind.j; omega),mul_zero]
    positivity
  rw [max_eq_right h]
  let t := (w.mass i L-ε*w.time)/Q
  have hp : 0 ≤ t := div_nonneg h hQ.le
  have h₀ : w.mass i L-ε*w.time = t*Q := (div_mul_cancel₀ _ hQ.ne').symm
  have h₁ := hl w hw.tube hw.time.le t hp
  have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ (i.power:ℝ)*t^i.j by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (1-ε)*A.K i*L^2 from
    mul_nonneg (mul_nonneg (sub_nonneg.mpr he'.le) hK.le) (sq_nonneg _))
  have h₄ : (1-ε)*A.K i*L^2*(t^i.j*Q) ≤ A.β*w.energy+ε*w.time*L^(2*k) := by
    rw [h₀,show (i.j:ℝ) = (i.power:ℝ)+1 by simp [Kind.j]] at h₁
    rw [Kind.j,pow_succ t] at h₁ h₃ ⊢
    linarith only [h₁,h₃]
  rw [h₀,mul_pow,show Q^i.j = Q^i.power*Q by rw [Kind.j,pow_succ]]
  linarith only [mul_le_mul_of_nonneg_left h₄ (pow_pos hQ i.power).le]
end Jet

end Switching.Two
