module
public import MCSSStatementBase

public import MatrixSpeed

@[expose] public section

/-! At fixed x, the partial derivative in eta includes the derivative
of the inverse parameter, and the derivative of the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

def lift (p : Plane) : State := (p.1,p.2,0)
def param (p : Plane) := (change_tangent.inv (lift p)).1
def factor (p : Plane) := clock (lift p)
def centerP (x : ℝ) : Plane := (x,ψ x)
def physicalH (p : Plane) := potential p.1 p.2
def physicalG (p : Plane) := g p.1 p.2

@[simp] theorem lift_zero : lift 0 = 0 := rfl
@[simp] theorem centerP_zero : centerP 0 = 0 := by simp [centerP]
@[simp] theorem factor_zero : factor 0 = 1 := clock_zero
@[simp] theorem param_zero : param 0 = 0 := by simp [param]

theorem lift_analytic (p : Plane) : AnalyticAt ℝ lift p :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p).prod analyticAt_const)

theorem centerP_analytic : AnalyticAt ℝ centerP 0 := analyticAt_id.prod ψ_analytic

theorem param_analytic : AnalyticAt ℝ param 0 :=
  (px.analyticAt _).comp (change_tangent.inverse_analytic.comp (f := lift) (lift_analytic 0))

theorem factor_analytic : AnalyticAt ℝ factor 0 :=
  analytic_clock.comp (f := lift) (lift_analytic 0)

theorem physicalH_analytic : AnalyticAt ℝ physicalH 0 :=
  analytic_speeds.2.comp (f := lift) (lift_analytic 0)

theorem physicalG_analytic : AnalyticAt ℝ physicalG 0 :=
  analytic_speeds.1.comp (f := lift) (lift_analytic 0)

theorem centerP_tends : Tendsto centerP (𝓝 (0:ℝ)) (𝓝 0) := by
  simpa using centerP_analytic.continuousAt.tendsto

theorem centerP_partial :
    ∀ᶠ x in 𝓝 (0:ℝ),
      deriv (potential x) (ψ x) =
        ((de param (centerP x)*dx height (along (χ x)) + de height (along (χ x)))*ω x -
         Hcurve (χ x)*de factor (centerP x)) / ω x^2 := by
  have ht : Tendsto along (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (analytic_along 0).continuousAt.tendsto
  filter_upwards [center_chart,
    centerP_tends.eventually param_analytic.eventually_analyticAt,
    centerP_tends.eventually factor_analytic.eventually_analyticAt,
    (ht.comp χ_tends).eventually analytic_height.eventually_analyticAt,
    analytic_ω.continuousAt.eventually_ne (show ω 0 ≠ 0 by simp)]
    with x hx hp hf hA hω
  have e : param (x,ψ x) = χ x := congrArg Prod.fst hx.1
  have ha : AnalyticAt ℝ height (param (x,ψ x),ψ x) := by rw [e]; exact hA
  have hp' := de_deriv (r := x) (η := ψ x) hp
  have hf' := de_deriv (r := x) (η := ψ x) hf
  have hd := joint_deriv (u := fun t => param (x,t)) (v := fun t => t)
    (r := ψ x) ha hp' (hasDerivAt_id' (ψ x))
  have hh := (hd.div hf' (show factor (x,ψ x) ≠ 0 from hω)).deriv
  simp only [one_mul,e] at hh
  exact hh

theorem de_comp (h : AnalyticAt ℝ A 0) :
    AnalyticAt ℝ (fun t => de A (centerP t)) 0 :=
  AnalyticAt.comp (g := de A) (f := centerP) (by rw [centerP_zero]; exact analytic_de h)
    centerP_analytic

theorem fixed_eta :
    Expansion 0 id 5 (fun t => deriv (potential t) (ψ t)) (fun _ => 0) := by
  obtain ⟨a,ha,ha'⟩ := partial_r.substitute χ_analytic χ_zero
  obtain ⟨b,hb,hb'⟩ := partial_eta.substitute χ_analytic χ_zero
  obtain ⟨c,hc,hc'⟩ := pulled_H
  have h₁ := de_comp param_analytic
  have h₂ := de_comp factor_analytic
  let w := fun x => ((de param (centerP x)*x*a x + b x)*ω x -
    (-gain*x^3+x^4*c x)*de factor (centerP x))
  have hw : AnalyticAt ℝ w 0 :=
    (((h₁.mul analyticAt_id).mul ha).add hb).mul analytic_ω |>.sub
      (((analyticAt_const.mul (analyticAt_id.pow 3)).add ((analyticAt_id.pow 4).mul hc)).mul h₂)
  refine ⟨fun t => w t / ω t^2,hw.div (analytic_ω.pow 2) (by simp),?_⟩
  filter_upwards [ha',hb',hc',centerP_partial] with t hx hy hz he
  rw [he,hx,hy,hz]
  unfold w
  simp only [id_eq]
  ring

end Switching.Two.Affine.Flow
