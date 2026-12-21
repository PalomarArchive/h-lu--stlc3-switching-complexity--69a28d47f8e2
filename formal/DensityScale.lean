module
public import MCSSStatementBase

public import AttainNormalize

@[expose] public section

/-! Parameters in units of active time. Here L is the reference half
duration and μ is the scaled active budget. -/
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

namespace Shape
variable (J : Shape F k)

def tip := J.ν/2
def armDensity (i : Kind) (μ : ℝ) := μ/2 * J.tip^(gamma k i)
theorem tip_pos : 0 < J.tip := half_pos J.νpos
theorem tip_time : 4/J.ν*J.tip = 2 := by
  have := J.νpos
  unfold tip; field_simp; norm_num
theorem armDensity_pos (i : Kind) (hμ : 0 < μ) : 0 < J.armDensity i μ :=
  mul_pos (half_pos hμ) (Real.rpow_pos_of_pos J.tip_pos _)
theorem armDensity_count (i : Kind) (μ : ℝ) :
    2*(i.m*J.armDensity i μ) = i.m*μ*J.tip^(gamma k i) := by unfold armDensity; ring

theorem armDensity_pow (i : Kind) (μ : ℝ) :
    (J.armDensity i μ)^i.power = μ^i.power/2^i.power*J.tip^(timePower k i) := by
  have hp : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  rw [armDensity,mul_pow,div_pow,← Real.rpow_mul_natCast J.tip_pos.le,gamma,
    div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]
end Shape

namespace Jet
variable (A : Jet J)
def price (i : Kind) (μ : ℝ) := A.K i * (Astar J.ν i)^i.j / μ^i.power
def gain (i : Kind) (μ : ℝ) := A.d * Bstar J.ν k - A.price i μ

theorem price_pos (i : Kind) (hμ : 0 < μ) : 0 < A.price i μ :=
  div_pos (mul_pos (A.Kpos i) (pow_pos (Astar_pos J.νpos i) _)) (pow_pos hμ _)
theorem gain_eq (i : Kind) (hμ : 0 < μ) :
    A.gain i μ = A.yieldRate i (μ^i.power)*Bstar J.ν k := by
  have hb := Bstar_pos J.νpos k
  unfold gain price yieldRate
  field_simp

theorem tip_gain : 2*A.armGain*J.tip^(2*k+1) = A.d*Bstar J.ν k := by
  have := J.νpos
  rw [armGain,Bstar,pow_succ J.tip,Shape.tip]
  field_simp

theorem tip_cost (i : Kind) (hμ : 0 < μ) :
    2*A.armCost i (J.armDensity i μ)*J.tip^(2*k+1) = A.price i μ := by
  have := J.νpos
  have := J.tip_pos
  have := i.αpos
  rw [armCost,initialCost,J.armDensity_pow,price,Astar_pow J.νpos.le,
    ← i.scale_eq J.order,pow_add J.tip]
  field_simp
  unfold Shape.tip
  cases i <;> norm_num [Kind.j,Kind.power] <;> ring_nf <;> field_simp

theorem tip_price (i : Kind) (hμ : 0 < μ) :
    -(2*A.armPrice i (J.armDensity i μ))*J.tip^(2*k+1) = A.gain i μ := by
  rw [armPrice,gain]
  linarith only [A.tip_gain,A.tip_cost i hμ]

theorem cont_gain (i : Kind) (hμ : 0 < μ) : ContinuousAt (A.gain i) μ := by
  unfold gain price
  fun_prop (disch := positivity)
end Jet

end Switching.Two
