module
public import MCSSStatementBase

public import DensityPositive

@[expose] public section

/-! Attainment of the infimum as a limit of normalized positive
Lipschitz densities. The estimates are pointwise before integration. -/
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

namespace Kind
variable (i : Kind)

theorem shifted_point (hx : 0 ≤ x) (hδ : 0 < δ) (hy : 0 < y) :
    x^2/((x+δ)^i.α/y)^i.power ≤ y^i.power*x^i.α := by
  have hs := Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hx hδ) i.α
  have hm := Real.rpow_le_rpow hx (le_add_of_nonneg_right hδ.le) i.αpos.le
  rw [div_pow,div_div_eq_mul_div,div_le_iff₀ (pow_pos hs _),← i.moment_pow hx,j,pow_succ]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hx i.α) hm i.power)
    (mul_nonneg (Real.rpow_nonneg hx i.α) (pow_pos hy i.power).le)
  linarith only [h]

theorem normalized_bounds (hν : 0 < ν) (hδ : 0 < δ) :
    (Astar ν i)^i.j ≤ expense ν i (i.normalized ν δ) ∧
    expense ν i (i.normalized ν δ) ≤ (Astar ν i+δ^i.α)^i.power*Astar ν i := by
  have hf := i.normalized_density hν hδ
  refine ⟨hf.lower i hν,?_⟩
  have ha : Continuous (fun t => (tent ν t)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (cont_tent ν)
  have h := intervalIntegral.integral_mono_on zero_le_one (hf.integrable ν i)
    ((ha.intervalIntegrable 0 1).const_mul ((i.total ν δ)^i.power))
    (fun t ht => i.shifted_point (tent_nonneg hν.le ht) hδ (i.total_pos hν hδ))
  rw [intervalIntegral.integral_const_mul,i.tent_low hν] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (i.total_pos hν hδ).le (i.total_bounds hν hδ).2 _) (Astar_pos hν i).le)

theorem normalized_limit (hν : 0 < ν) :
    Tendsto (fun δ => expense ν i (i.normalized ν δ)) (𝓝[>] 0) (𝓝 ((Astar ν i)^i.j)) := by
  have hr : Tendsto (fun δ : ℝ => δ^i.α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow i.αpos.ne'] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((Real.continuous_rpow_const i.αpos.le).tendsto 0))
  have h₁ := ((hr.const_add (Astar ν i)).pow i.power).mul_const (Astar ν i)
  rw [add_zero,← pow_succ] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (small_pos.mono (fun _ hδ => (i.normalized_bounds hν hδ).1))
    (small_pos.mono (fun _ hδ => (i.normalized_bounds hν hδ).2))

def lipExpenses (ν : ℝ) : Set ℝ :=
  {y | ∃ f : ℝ → ℝ, Density f ∧ (∃ K, LipschitzOnWith K f (Icc 0 1)) ∧ expense ν i f = y}

theorem density_inf (hν : 0 < ν) : IsGLB (i.lipExpenses ν) ((Astar ν i)^i.j) := by
  constructor
  · rintro _ ⟨f,hf,_,rfl⟩
    exact hf.lower _ hν
  intro y hy
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (i.normalized_limit hν)
  filter_upwards [small_pos] with δ hδ
  exact hy ⟨_,i.normalized_density hν hδ,i.normalized_lip hν hδ,rfl⟩
end Kind

end Switching.Two
