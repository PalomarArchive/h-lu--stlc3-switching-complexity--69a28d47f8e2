module
public import MCSSStatementBase

public import MatrixFixed

@[expose] public section

/-! At x=0 the signed parameter is zero throughout the slice.
This gives the curvature in the *physical abscissa* chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

theorem second_of_square (hv : AnalyticAt ℝ v 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), u x = x^2*v x) :
    deriv (deriv u) 0 = 2*v 0 := by
  have he : u =ᶠ[𝓝 (0:ℝ)] (fun x => x^2*v x) := h
  have hd : deriv u =ᶠ[𝓝 (0:ℝ)] (fun x => 2*x*v x+x^2*deriv v x) := by
    filter_upwards [he.deriv,hv.eventually_analyticAt] with x hx ha
    rw [hx]
    have hh := (((hasDerivAt_id' x).pow 2).mul ha.differentiableAt.hasDerivAt).deriv
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      using! hh
  rw [hd.deriv_eq]
  have h₁ := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul hv.differentiableAt.hasDerivAt).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul hv.deriv.differentiableAt.hasDerivAt)
  simpa only [Pi.pow_apply,one_mul,mul_one,mul_zero,zero_mul,Nat.reduceSub,
    pow_one,zero_pow (by decide : 2 ≠ 0),add_zero] using! h₁.deriv

def f₂ (η : ℝ) := -1/4-9*η/8+474617*η^2/2016
def f₁ (η : ℝ) := -1/2-27*η/8+474617*η^2/504
def weight (η : ℝ) := (2*f₂ η-f₁ η*(4+8*η*f₂ η))/base η 0

theorem transverse :
    ∀ᶠ η in 𝓝 (0:ℝ), potential 0 η = η^2*weight η := by
  have ht : Tendsto (fun y : ℝ => ((0,y,0) : State)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun y : ℝ => ((0,y,0) : State)) by fun_prop).tendsto _
  filter_upwards [ht.eventually change_tangent.left,ht.eventually local_base] with y h hh
  rw [change_slice] at h
  have hd : base y 0 ≠ 0 := hh
  have h₀ : D 0 y 0 = 1 := by
    rw [D,div_eq_iff hd,pulled_zero]
    norm_num [read,plus,base]
    ring
  have hg : G 0 y 0 = 4*y+8*f y := by
    rw [G,h₀,pulled_zero]
    norm_num [read,plus,dy]
    ring
  have hz : H 0 y 0 = 2*f y-fp y*(4*y+8*f y) := by
    rw [H,hg,h₀,pulled_zero]
    norm_num [read,plus,dz]
    ring
  have hω : clock (0,y,0) = base y 0 := by
    simp [clock,back,h,base]
  rw [potential,speedH,hω,h]
  change H 0 y 0 / base y 0 = _
  rw [hz,weight]
  unfold f fp f₁ f₂
  ring

theorem curvature : deriv (deriv (potential 0)) 0 = 3 := by
  have hd : AnalyticAt ℝ weight 0 := by
    have hb : AnalyticAt ℝ (fun η => base η 0) 0 := analytic_base analyticAt_id analyticAt_const
    exact AnalyticAt.div (f := fun η => 2*f₂ η-f₁ η*(4+8*η*f₂ η))
      (by unfold f₂ f₁; fun_prop) hb (by norm_num [base,f])
  rw [second_of_square hd transverse]
  norm_num [weight,f₁,f₂,base,f]

theorem g_slope : g 0 0 = 0 ∧ deriv (fun x => g x 0) 0 = 2 := by
  have h₁ := g_expansion.value rfl (by decide)
  have h₂ := Expansion.differentiate (n := 2) g_expansion (by fun_prop)
  have h₃ : deriv gh 0 = 2 := by
    rw [h₂.value rfl (by decide)]
    have h := hasDerivAt_id' (0:ℝ)
    simpa using! ((h.const_mul 2).add ((h.pow 2).const_mul 21)).deriv
  have h₄ : deriv ψ 0 = 0 := by simpa using ψ_deriv.value rfl (by decide)
  have h₅ := ψ_analytic.differentiableAt.hasDerivAt
  rw [h₄] at h₅
  have he : AnalyticAt ℝ physicalG ((0:ℝ),ψ 0) := by rw [ψ_zero]; exact physicalG_analytic
  have h₆ : HasDerivAt gh (dx physicalG ((0:ℝ),ψ 0)) 0 := by
    have hh := joint_deriv (u := fun t => t) he (hasDerivAt_id' 0) h₅
    rw [one_mul,zero_mul,add_zero] at hh
    exact hh
  have h₇ := h₆.deriv.symm.trans h₃
  rw [ψ_zero] at h₇
  exact ⟨by simpa [gh] using h₁,(dx_deriv (r := 0) (η := 0) physicalG_analytic).deriv.trans h₇⟩

end Switching.Two.Affine.Flow
