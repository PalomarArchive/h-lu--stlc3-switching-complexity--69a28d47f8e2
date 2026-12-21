module
public import MCSSStatementBase

public import StrictCharge
public import SignedReference

@[expose] public section

/-! Scale a sampled prefix using its physical duration and its integer allocation before the three closing pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

open Smoothing

def allocation (i : Kind) (q : ℕ) := charge i q - 3

theorem allocation_cast (i : Kind) (q : ℕ) : (allocation i q:ℝ) = i.m*q := by
  cases i <;> simp [allocation,charge,Kind.m]

theorem physical_ratio {τ : ℝ → ℝ} (h : Tendsto (fun L => τ L/(2*L)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun L => τ L/L) (𝓝[>] 0) (𝓝 2) := by
  have hh := h.const_mul 2
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [small_pos] with L hL
  field_simp

theorem scaled_index {τ : ℝ → ℝ} (hC : 0 < C)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0)
      (𝓝 (sampleRate k i (b*C))))
    (ht : Tendsto (fun L => τ L/(2*L)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun L => (allocation i (N L):ℝ)*(τ L)^(gamma k i)/C) (𝓝[>] 0) (𝓝 b) := by
  have h := physical_ratio ht
  have ha := ((hN.const_mul i.m).mul
    (h.rpow_const (p := gamma k i) (Or.inl two_ne_zero))).div_const C
  rw [sampleRate,Real.div_rpow zero_le_one zero_le_two,Real.one_rpow] at ha
  have hm := i.mpos
  have hp := Real.rpow_pos_of_pos zero_lt_two (gamma k i)
  rw [show i.m*(b*C*(1/(2:ℝ)^(gamma k i))/i.m)*2^(gamma k i)/C = b by field_simp] at ha
  apply ha.congr'
  filter_upwards [small_pos,h.eventually_const_lt zero_lt_two] with L hL hp'
  have ht' : 0 < τ L := by simpa using (lt_div_iff₀ hL).mp hp'
  rw [allocation_cast,Real.div_rpow ht'.le hL.le]
  have := Real.rpow_pos_of_pos hL (gamma k i)
  field_simp

theorem scaled_height {τ Z : ℝ → ℝ} (hν : 0 < ν) (hd : 0 < d) (hK : 0 < K)
    (hb : 0 < b) (e : ℝ)
    (hz : Tendsto (fun L => Z L/L^(2*k+1)) (𝓝[>] 0)
      (𝓝 (K/(sampleRate k i (b*Cstar ν d K k i))^i.power*expense ν i (density i e) -
        d*Bstar ν k)))
    (ht : Tendsto (fun L => τ L/(2*L)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun L => -Z L/(Rstar ν d k*(τ L)^(2*k+1))) (𝓝[>] 0)
      (𝓝 (signedModel i ν e b)) := by
  have hm := i.mpos
  have hA := Astar_pos hν i
  have hB := Bstar_pos hν k
  have hR : 0 < Rstar ν d k := by unfold Rstar; positivity
  have ha := hz.neg.div (((physical_ratio ht).pow (2*k+1)).const_mul (Rstar ν d k))
    (by positivity)
  rw [sampleRate_power,activeBudget,mul_pow,Cstar_pow hν hd hK,criticalPower] at ha
  convert ha.congr' (show (fun L => -(Z L/L^(2*k+1))/(Rstar ν d k*(τ L/L)^(2*k+1))) =ᶠ[𝓝[>] 0]
    (fun L => -Z L/(Rstar ν d k*(τ L)^(2*k+1))) from by
      filter_upwards [small_pos] with L hL
      rw [div_pow,← neg_div,mul_div_assoc',div_div_div_cancel_right₀ (pow_ne_zero _ hL.ne')]) using 2
  unfold signedModel Rstar
  field_simp
  ring

end Switching.Two.Paper
