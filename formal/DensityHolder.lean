module
public import MCSSStatementBase

public import DensityTent

@[expose] public section

/-! The density inequality by integrating the same supporting line
as for the actual count of live pieces. Continuity suffices here. -/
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

open MeasureTheory

structure Density (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t
  mass : (∫ t in (0:ℝ)..1, f t) = 1

def expense (ν : ℝ) (i : Kind) (f : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, (tent ν t)^2/(f t)^i.power

variable {f : ℝ → ℝ}
theorem Density.integrable (hf : Density f) (ν : ℝ) (i : Kind) :
    IntervalIntegrable (fun t => (tent ν t)^2/(f t)^i.power) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact ((cont_tent ν).pow 2).continuousOn.div (hf.cont.pow i.power)
    (fun t ht => (pow_pos (hf.pos t ht) _).ne')

theorem Kind.density_point (i : Kind) (hx : 0 ≤ x) (hy : 0 < y) (ht : 0 ≤ t) :
    (i.j:ℝ)*t^i.power*x^i.α-(i.power:ℝ)*t^i.j*y ≤ x^2/y^i.power := by
  have hh := mul_le_mul_of_nonneg_right
    (i.tangent (div_nonneg (Real.rpow_nonneg hx i.α) hy.le) ht) hy.le
  rw [div_pow,i.moment_pow hx,show y^i.j = y^i.power*y by rw [j,pow_succ],
    add_mul,mul_assoc,div_mul_cancel₀ _ hy.ne',
    div_mul_eq_mul_div, mul_div_mul_right _ _ hy.ne'] at hh
  exact sub_le_iff_le_add.mpr hh

theorem Density.lower (hf : Density f) (i : Kind) (hν : 0 < ν) :
    (Astar ν i)^i.j ≤ expense ν i f := by
  let a := Astar ν i
  have ha : 0 < a := Astar_pos hν i
  have hc : Continuous (fun t => (tent ν t)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (cont_tent _)
  have h₁ := (hc.intervalIntegrable (μ := volume) 0 1).const_mul ((i.j:ℝ)*a^i.power)
  have h₂ := (hf.cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul
    ((i.power:ℝ)*a^i.j)
  have h := intervalIntegral.integral_mono_on zero_le_one (h₁.sub h₂) (hf.integrable ν i)
    (fun t ht => i.density_point (tent_nonneg hν.le ht) (hf.pos t ht) ha.le)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hf.mass,i.tent_low hν] at h
  have hh : (i.j:ℝ)*a^i.power*Astar ν i-(i.power:ℝ)*a^i.j*1 = (Astar ν i)^i.j := by
    simp only [a,Kind.j,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  rwa [hh] at h

end Switching.Two
