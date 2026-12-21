module
public import MCSSStatementBase

public import DensitySelect

@[expose] public section

/-! Equality in the limiting height estimate forces equality for
the time fraction, the high moment and the energy separately. -/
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
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}
variable {W₀ : ℝ → AxisWord F i}
namespace Saturates
variable (h : Saturates A i N₀ μ W₀)
include h

theorem small : Tendsto (fun L => (W₀ L).halfTime) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    (h.feasible.mono fun _ hw => hw.pos.le) (h.feasible.mono fun _ hw => hw.time),
    h.feasible.mono (fun _ hw => hw.pos)⟩

theorem descent : ∀ᶠ L in 𝓝[>] 0, Descent J (W₀ L).halfTime (W₀ L).trip := by
  filter_upwards [h.small.eventually J.descent,h.feasible] with L hd hw
  exact hd _ i.pc hw.neg (by unfold AxisWord.halfTime; ring)

theorem rate : 0 < A.yieldRate i (μ^i.power) := by
  have hh := h.gain
  rw [A.gain_eq i h.positive] at hh
  exact pos_of_mul_pos_left hh (Bstar_pos J.νpos k).le

theorem estimates (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0,
      (W₀ L).depth k L ≤ (W₀ L).depth k (W₀ L).halfTime ∧
      (W₀ L).depth k (W₀ L).halfTime ≤ A.gain i μ+ε ∧
      (W₀ L).depth k (W₀ L).halfTime ≤ A.yieldRate i (μ^i.power)*
        (W₀ L).trip.normB k (W₀ L).halfTime+ε := by
  have hM := pow_pos h.positive i.power
  filter_upwards [h.feasible,h.descent,h.small.eventually (A.yield_bound i hM he),
    h.small.eventually (A.normalized_upper i hM he)] with L hf hw h₁ h₂
  let w := (W₀ L).trip
  let l := (W₀ L).halfTime
  have hl : 0 < l := hf.pos
  have hr : l ≤ L := hf.time
  have hn : 0 < (w.pieces i:ℝ) := by
    have hh : 0 < w.liveCount := Trip.live_pos hw
    exact Nat.cast_pos.mpr (hh.trans_le (w.live_pieces i))
  have hq : (w.pieces i:ℝ)*l^(gamma k i) ≤ μ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hr (gamma_pos J.order i).le)
      hn.le).trans hf.active
  have hQ : (w.pieces i:ℝ)^i.power*l^(timePower k i) ≤ μ^i.power := by
    rw [← gamma_power k i hl]
    exact pow_le_pow_left₀ (by positivity) hq _
  refine ⟨div_le_div_of_nonneg_left (neg_pos.mpr hf.neg).le (pow_pos hf.pos _)
    (pow_le_pow_left₀ hf.pos.le hf.time _),?_,h₁ hw _ hn le_rfl hQ⟩
  rw [A.gain_eq i h.positive]
  simpa only [AxisWord.depth,max_eq_right h.rate.le] using h₂ hw _ hn le_rfl hQ

theorem reference :
    Tendsto (fun L => (W₀ L).depth k L) (𝓝[>] 0) (𝓝 (A.gain i μ)) := by
  apply tendsto_order.mpr
  refine ⟨h.lower,?_⟩
  intro x hx
  filter_upwards [h.estimates (half_pos (sub_pos.mpr hx))] with L hL
  linarith only [hx,hL.1,hL.2.1]

theorem actual :
    Tendsto (fun L => (W₀ L).depth k (W₀ L).halfTime) (𝓝[>] 0) (𝓝 (A.gain i μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [h.lower _ hx,h.estimates one_pos] with L hL hL'
    exact hL.trans_le hL'.1
  · intro x hx
    filter_upwards [h.estimates (half_pos (sub_pos.mpr hx))] with L hL
    linarith only [hx,hL.2.1]
end Saturates

end Switching.Two
