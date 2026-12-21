module

public import AuxSeed.SharpCount

@[expose] public section

/-! Active arcs count precisely the positive weights. A zero-weight
piece has positive physical duration but makes no contribution to this
count or to an active integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}


def liveCharge (u : ℝ) : ℕ := if u = -1 then 0 else 1

theorem charge_iff (hu : PC u) : liveCharge u = 1 ↔ 0 < wt u := by
  by_cases h : u = -1
  · norm_num [liveCharge,h,wt]
  · have hp := lt_of_le_of_ne hu.1 (Ne.symm h)
    simp [liveCharge,h,show 0 < wt u by unfold wt; linarith]

namespace Trip

def liveCount : {a b : State} → Trip F C a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (u := u) _ _ w => w.liveCount + liveCharge u

theorem live_le (w : Trip F C a b) : w.liveCount ≤ w.len := by
  induction w with
  | nil => exact le_rfl
  | @cons a b c u hu s w ih =>
    rw [len,liveCount]
    exact Nat.add_le_add ih (by unfold liveCharge; split <;> decide)

theorem live_plus (w : Trip F End a b) : w.liveCount = w.plus := by
  induction w with
  | nil => rfl
  | @cons a b c u hu s w ih =>
    rcases hu with rfl|rfl <;> norm_num [liveCount,plus,liveCharge,ih]

theorem live_pieces (i : Kind) (w : Trip F i.allows a b) : w.liveCount ≤ w.pieces i := by
  cases i
  · exact w.live_plus.le
  · exact w.live_le

theorem live_bound (i : Kind) (w : Trip F i.allows a b) (hs : w.On (Regular F)) :
    ∃ v : Trip F i.allows a b, v.time = w.time ∧ v.len ≤ w.len ∧
      i.m*(v.liveCount:ℝ) ≤ (w.len:ℝ)+1 := by
  obtain ⟨v,ht,hl,hp⟩ := count i w hs
  exact ⟨v,ht,hl,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (live_pieces i v))
    i.mpos.le).trans hp⟩

theorem live_zero {w : Trip F C a b} (h : w.liveCount = 0) (f : State → ℝ) :
    w.active f = 0 := by
  induction w with
  | nil => rfl
  | @cons a b c u hu s w ih =>
    rw [liveCount,Nat.add_eq_zero_iff] at h
    have hu' : u = -1 := by by_contra he; simp [liveCharge,he] at h
    rw [active_cons,ih h.1,show wt u = 0 by rw [hu']; norm_num [wt],zero_mul,add_zero]

theorem live_pos {w : Trip F C 0 (0,0,z)} (h : Descent J L w) : 0 < w.liveCount := by
  by_contra! hn
  have he := h.active_const 1
  rw [live_zero (Nat.eq_zero_of_le_zero hn),mul_one] at he
  exact h.pos.ne he
end Trip

end ProofSeedSwitching.Two
