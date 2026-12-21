module
public import MCSSStatementBase

public import PaperTune

@[expose] public section

/-! Integer active blocks and explicit charge for all extra pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def blocks (k : ℕ) (i : Kind) (μ L : ℝ) := ⌈μ/L^(gamma k i)⌉₊

theorem block_bounds (k : ℕ) (i : Kind) (hμ : 0 < μ) (hL : 0 < L) :
    μ ≤ (blocks k i μ L:ℝ)*L^(gamma k i) ∧
    (blocks k i μ L:ℝ)*L^(gamma k i) < μ+L^(gamma k i) := by
  have hp := Real.rpow_pos_of_pos hL (gamma k i)
  have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hμ hp).le) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hc
  exact ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),hc⟩

theorem block_limit (hk : 4 ≤ k) (i : Kind) (hμ : 0 < μ) :
    Tendsto (fun L => (blocks k i μ L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ) := by
  have hu := (small_gamma hk i).const_add μ
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (small_pos.mono fun _ h => (block_bounds k i hμ h).1)
    (small_pos.mono fun _ h => (block_bounds k i hμ h).2.le)

theorem Realization.with_budget (p : Realization F G i k ν β d E N W V U₀ B K)
    (hc : ClosingLaw F ξ) (hξ : SectionLaw ξ) (hk : 4 ≤ k)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    (hs : 0 < s) (hδ : 0 < δ) (ht : (2+δ)*s ≤ 1) (hy : i.m*μ < y*s^(gamma k i))
    (hr : 0 < r) (hr' : r < (d*Bstar ν k-E)*s^(2*k+1)) :
    ∀ᶠ T in 𝓝[>] 0, ∀ q : ℕ, y ≤ (q:ℝ)*T^(gamma k i) →
      Prefix (U₀ (s*T)) T q (r*T^(2*k+1)) := by
  have hp := pow_pos hs (2*k+1)
  have hf := p.fill hξ hc hk (div_pos hr hp) ((div_lt_iff₀ hp).mpr hr') hδ
  have hb := (hN.const_mul i.m).add ((small_gamma hk i).const_mul 3)
  rw [mul_zero,add_zero] at hb
  filter_upwards [small_pos,small_uniform hf s,small_uniform (hb.eventually_lt_const hy) s]
    with T hT h₁ h₂ q hq
  have hL := mul_pos hs hT
  have hn : i.m*N (s*T)+3 ≤ (q:ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL (gamma k i))
    rw [add_mul,mul_assoc]
    apply (h₂ _ hL le_rfl).le.trans
    rw [Real.mul_rpow hs.le hT.le,mul_comm (s^_),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (Real.rpow_pos_of_pos hs _).le
  have hu : (2+δ)*(s*T) ≤ T := by
    rw [← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right ht hT.le
  have hh := h₁ _ hL le_rfl _ q hu hn
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hh
  exact hh

end Switching.Two.Paper
