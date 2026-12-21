module
public import MCSSStatementBase

public import PaperCurveBounds

@[expose] public section

/-! Taylor control in the horizontal argument, Lipschitz control in
both arguments, with constants independent of each shooting parameter. -/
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
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}

open Affine.Flow

structure RateBounds (g : ℝ → ℝ → ℝ) (κ C r : ℝ) : Prop where
  radius : 0 < r
  constant : 1 ≤ C
  lip : ∀ x y z a, |x| ≤ r → |y| ≤ r → |z| ≤ r → |a| ≤ r →
    |g x y-g z a| ≤ C*(|x-z|+|y-a|)
  gradient : ∀ x y, |x| ≤ r → |y| ≤ r →
    AnalyticAt ℝ (Function.uncurry g) (x,y) ∧
    |dx (Function.uncurry g) (x,y)-κ| ≤ C*‖((x,y):Plane)‖

theorem Normal.rate_bounds (N : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) :
    ∃ C r, RateBounds g (2*c*ν) C r := by
  let A := Function.uncurry g
  have h₀ : dx A 0 = 2*c*ν :=
    (dx_deriv (r := 0) (η := 0) N.horizontal).deriv.symm.trans D₀.slope.2
  obtain ⟨K,hK,hk⟩ := near_linear (f := fun p => dx A p-2*c*ν)
    ((analytic_dx N.horizontal).contDiffAt.sub contDiffAt_const) (sub_eq_zero.mpr h₀)
  obtain ⟨P,S,hS,hP⟩ := (N.horizontal.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (N.horizontal.eventually_analyticAt.and (hk.and (eventually_mem_set.mpr hS)))
  have hw (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) := hb (mem_closedBall_zero_iff.mpr
    (show ‖((x,y):Plane)‖ ≤ r from norm_prod_le_iff.mpr ⟨hx,hy⟩))
  let C := K+(P:ℝ)+1
  refine ⟨C,r,hr,by unfold C; linarith [P.coe_nonneg],?_,?_⟩
  · intro x y z a hx hy hz ha
    have ht := hP.norm_sub_le (hw x y hx hy).2.2 (hw z a hz ha).2.2
    apply ht.trans
    apply mul_le_mul (by unfold C; linarith only [hK]) _ (norm_nonneg _) (by unfold C; positivity)
    exact norm_prod_le_iff.mpr ⟨le_add_of_nonneg_right (abs_nonneg _),
      le_add_of_nonneg_left (abs_nonneg _)⟩
  intro x y hx hy
  exact ⟨(hw x y hx hy).1,(hw x y hx hy).2.1.trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith only [P.coe_nonneg]) (norm_nonneg _))⟩

namespace RateBounds
variable (B₀ : RateBounds g κ C r)
include B₀

theorem expansion (hL : L ≤ r) (hx : |x| ≤ L) (hz : |z| ≤ L)
    (ha : |a| ≤ L) (hy : |y| ≤ r) :
    |g x y-g z a-κ*(x-z)| ≤ C*L*|x-z|+C*|y-a| := by
  have hc := zero_le_one.trans B₀.constant
  have h₁ := B₀.lip x y x a (hx.trans hL) hy (hx.trans hL) (ha.trans hL)
  rw [sub_self,abs_zero,zero_add] at h₁
  obtain ⟨t,ht,_,he⟩ := between hx hz (f := fun t => g t a)
    (v := fun t => dx (Function.uncurry g) (t,a))
    (fun t ht => dx_deriv (B₀.gradient t a (ht.trans hL) (ha.trans hL)).1)
  have h₂ : |dx (Function.uncurry g) (t,a)-κ| ≤ C*L :=
    (B₀.gradient t a (ht.trans hL) (ha.trans hL)).2.trans (mul_le_mul_of_nonneg_left
      (norm_prod_le_iff.mpr ⟨ht,ha⟩) hc)
  have h₃ : g x y-g z a-κ*(x-z) = (dx (Function.uncurry g) (t,a)-κ)*(x-z)+(g x y-g x a) := by
    linarith only [he]
  rw [h₃]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)) h₁
end RateBounds

end Switching.Two.Paper
