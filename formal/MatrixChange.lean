module
public import MCSSStatementBase

public import MatrixAbscissa

@[expose] public section

/-! Transport monomials through the near-identity parametrization.
Powers retain one more order than needed at the eighth-order term. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

variable {u' v' : ℝ → ℝ} {m n : ℕ}

theorem Expansion.add (h : Expansion 0 id n u v) (h' : Expansion 0 id n u' v') :
    Expansion 0 id n (fun x => u x+u' x) (fun x => v x+v' x) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := h'
  refine ⟨fun x => a x+b x,ha.add hb,?_⟩
  filter_upwards [he,hf] with x hx hy
  rw [hx,hy]
  ring

theorem Expansion.const_mul (h : Expansion 0 id n u v) (a : ℝ) :
    Expansion 0 id n (fun x => a*u x) (fun x => a*v x) := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨fun x => a*b x,analyticAt_const.mul hb,?_⟩
  filter_upwards [he] with x hx
  rw [hx]
  ring

theorem power_change (m : ℕ) :
    Expansion 0 id (m+2) (fun x => (χ x)^m) (fun x => x^m) := by
  induction m with
  | zero => exact Expansion.agree (by simp) _ _
  | succ m ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := χ_expansion
    refine ⟨fun x => a x + b x + x^2*a x*b x,by fun_prop,?_⟩
    filter_upwards [he,hf] with x hx hy
    simp only [id_eq] at hx hy ⊢
    rw [pow_succ (χ x),hx,hy]
    simp only [pow_add]
    ring

theorem ψ_expansion : Expansion 0 id 4 ψ (fun x => 3/2*x^2+19*x^3) := by
  have h₁ := (power_change 2).const_mul (3/2)
  have h₂ := ((power_change 3).trim analyticAt_id (by decide : 4 ≤ 3+2)).const_mul 19
  have h₃ : Expansion 0 id 4 (fun x => best*(χ x)^4) (fun _ => 0) := by
    have h₄ := ((power_change 4).trim analyticAt_id (by decide : 4 ≤ 4+2)).const_mul best
    refine h₄.chain ⟨fun _ => best,analyticAt_const,?_⟩
    filter_upwards with x
    simp [mul_comm]
  simpa only [add_zero] using! (h₁.add h₂).add h₃

theorem pulled_G :
    Expansion 0 id 3 (fun x => Gcurve (χ x)) (fun x => 2*x+21*x^2) := by
  apply (G_expansion.substitute χ_analytic χ_zero).chain
  exact (χ_expansion.const_mul 2).add
    (((power_change 2).trim analyticAt_id (by decide : 3 ≤ 2+2)).const_mul 21)

theorem pulled_H :
    Expansion 0 id 9 (fun x => Hcurve (χ x)) (fun x => -gain*x^8) := by
  apply (level_value.substitute χ_analytic χ_zero).chain
  exact ((power_change 8).trim analyticAt_id (by decide : 9 ≤ 8+2)).const_mul (-gain)

theorem pulled_Z : Expansion 0 id 2 (fun x => Z (χ x)) (fun _ => 0) := by
  have h : Expansion 0 id 2 Z (fun _ => 0) := by
    refine (Z_expansion.trim analyticAt_id (by decide : 2 ≤ 3)).chain
      ⟨fun _ => 1/2,analyticAt_const,?_⟩
    filter_upwards with x
    simp [div_eq_mul_inv]
  exact h.substitute χ_analytic χ_zero

def point (x : ℝ) : State := (x,ψ x,0)
def center (x : ℝ) : State := (χ x,ψ x,0)
theorem point_analytic : AnalyticAt ℝ point 0 := analyticAt_id.prod (ψ_analytic.prod analyticAt_const)
theorem center_analytic : AnalyticAt ℝ center 0 := χ_analytic.prod (ψ_analytic.prod analyticAt_const)
@[simp] theorem point_zero : point 0 = 0 := by simp [point]
@[simp] theorem center_zero : center 0 = 0 := by simp [center]

theorem center_chart :
    ∀ᶠ x in 𝓝 (0:ℝ), change_tangent.inv (point x) = center x ∧
      back (point x) = surface (χ x) (curve (χ x)) ∧ clock (point x) = 1-87*Z (χ x) := by
  have ht : Tendsto center (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using center_analytic.continuousAt.tendsto
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), X (χ x) = x := X_tangent.right
  filter_upwards [ht.eventually change_tangent.left,hh] with x h hx
  have he : change (center x) = point x := Prod.ext hx rfl
  rw [he] at h
  refine ⟨h,?_,?_⟩
  · rw [back,Function.comp_apply,h]; rfl
  rw [clock,back,Function.comp_apply,h]
  rfl

end Switching.Two.Affine.Flow
