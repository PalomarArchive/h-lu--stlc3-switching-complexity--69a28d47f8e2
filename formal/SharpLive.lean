module
public import MCSSStatementBase

public import SharpNormalize

@[expose] public section

/-! The local estimate with the actual number q of active pieces,
including the interval alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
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

namespace Trip
def scaledCost (w : Trip F C a b) (i : Kind) (β L : ℝ) :=
  (w.liveCount:ℝ)^i.power*(β*w.energy)/L^(i.j+2)

theorem cost_eq (w : Trip F C a b) (i : Kind) (β : ℝ) (hk : 4 ≤ k) (hL : 0 < L) :
    w.scaledCost i β L =
      (w.liveCount:ℝ)^i.power*L^(timePower k i)*(β*w.normE k L) := by
  rw [scaledCost,w.energy_eq k hL,← i.scale_eq hk,pow_add L]
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem charged (w : Trip F C a b) (i : Kind) (k : ℕ)
    (hL : 0 < L) (hb : (w.len:ℝ)*L^(gamma k i) ≤ M) :
    (w.liveCount:ℝ)^i.power*L^(timePower k i) ≤ M^i.power := by
  rw [← gamma_power k i hL]
  have he : (w.liveCount:ℝ) ≤ w.len := Nat.cast_le.mpr w.live_le
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right he
    (by positivity)).trans hb) _
end Trip

theorem Jet.local_count (A : Jet J) (i : Kind) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} (w : Trip F i.allows 0 (0,0,z)),
      z < 0 → w.time = 2*L → (w.len:ℝ)*L^(gamma k i) ≤ M →
      A.K i*(w.normA i L)^i.j ≤ w.scaledCost i A.β L+ε ∧
      w.scaledCost i A.β L ≤ M^i.power*(A.β*J.cap) := by
  filter_upwards [A.live_estimate i (M^i.power) he,J.descent] with L hl hh z w hz ht hb
  have hw := hh w i.pc hz ht
  have hL := hw.pos
  have hn : 0 < (w.liveCount:ℝ) := Nat.cast_pos.mpr (Trip.live_pos hw)
  have hc := w.charged i k hL hb
  rw [w.cost_eq i A.β J.order hL]
  exact ⟨hl hw _ hn le_rfl hc, mul_le_mul hc (mul_le_mul_of_nonneg_left hw.normE.2 A.βpos.le)
    (mul_nonneg A.βpos.le hw.normE.1) ((show 0 ≤ (w.liveCount:ℝ)^i.power*L^(timePower k i)
      by positivity).trans hc)⟩

end Switching.Two
