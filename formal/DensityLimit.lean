module
public import MCSSStatementBase

public import DensityEstimate

@[expose] public section

/-! The total time tends to the prescribed time and the normalized
integrals attain their optimal values individually. -/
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

theorem fraction_pow :
    Tendsto (fun L => ((W₀ L).halfTime/L)^(2*k+1)) (𝓝[>] 0) (𝓝 1) := by
  have hh := h.reference.div h.actual h.gain.ne'
  rw [div_self h.gain.ne'] at hh
  apply hh.congr'
  filter_upwards [h.feasible,small_pos] with L hf hL
  have hz := hf.neg.ne
  have ht := hf.pos
  simp only [Pi.div_apply,AxisWord.depth,div_pow]
  field_simp

theorem fraction :
    Tendsto (fun L => (W₀ L).halfTime/L) (𝓝[>] 0) (𝓝 1) := by
  have hh := h.fraction_pow.rpow_const (p := (((2*k+1:ℕ):ℝ)⁻¹)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hh
  apply hh.congr'
  filter_upwards [h.feasible,small_pos] with L hf hL
  exact Real.pow_rpow_inv_natCast (div_pos hf.pos hL).le (by omega)

theorem normB :
    Tendsto (fun L => (W₀ L).trip.normB k (W₀ L).halfTime) (𝓝[>] 0) (𝓝 (Bstar J.ν k)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hh : A.yieldRate i (μ^i.power)*x < A.gain i μ := by
      rw [A.gain_eq i h.positive]
      exact mul_lt_mul_of_pos_left hx h.rate
    obtain ⟨y,hy,hy'⟩ := exists_between hh
    filter_upwards [h.lower _ hy',h.estimates (sub_pos.mpr hy)] with L hL hL'
    apply lt_of_mul_lt_mul_left _ h.rate.le
    linarith only [hL,hL'.1,hL'.2.2]
  · intro x hx
    filter_upwards [h.small.eventually (J.moments i (half_pos (sub_pos.mpr hx))),h.descent]
      with L hL hw
    linarith only [hx,(hL hw).1]

theorem normE :
    Tendsto (fun L => A.β*(W₀ L).trip.normE k (W₀ L).halfTime)
      (𝓝[>] 0) (𝓝 (A.price i μ)) := by
  have h₁ := (h.normB.const_mul A.d).sub h.actual
  rw [Jet.gain,sub_sub_cancel] at h₁
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos he),h.descent,
    h.small.eventually (A.height (half_pos he))] with L hL hw hh
  rw [Real.dist_eq] at hL ⊢
  simp only [AxisWord.depth] at hL
  obtain ⟨h₂,h₃⟩ := abs_lt.mp hL
  obtain ⟨h₄,h₅⟩ := abs_le.mp (hh hw)
  apply abs_lt.mpr
  constructor <;> linarith only [h₂,h₃,h₄,h₅]

theorem amplitude :
    Tendsto (fun L => (W₀ L).trip.amplitude k/L^(2*k+1)) (𝓝[>] 0)
      (𝓝 (Bstar J.ν k)) := by
  have hh := h.normB.mul h.fraction_pow
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [h.feasible,small_pos] with L hf hL
  have ht := hf.pos
  simp only [Trip.normB,div_pow]
  field_simp

theorem energy :
    Tendsto (fun L => A.β*(W₀ L).trip.energy/L^(2*k+1)) (𝓝[>] 0)
      (𝓝 (A.price i μ)) := by
  have hh := h.normE.mul h.fraction_pow
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [h.feasible,small_pos] with L hf hL
  have ht := hf.pos
  simp only [Trip.normE,div_pow]
  field_simp
end Saturates

end Switching.Two
