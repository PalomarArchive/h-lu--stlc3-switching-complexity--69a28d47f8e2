module
public import MCSSStatementBase

public import MatrixChange

@[expose] public section

/-! Surface rates after implicit inversion of the first coordinate
and division by the physical clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}


def g (x y : ℝ) := speedG (x,y,0)
def potential (x y : ℝ) := speedH (x,y,0)
def ω (x : ℝ) := clock (point x)
def gh (x : ℝ) := g x (ψ x)
def hh (x : ℝ) := potential x (ψ x)

@[simp] theorem ω_zero : ω 0 = 1 := by simp [ω]
theorem analytic_ω : AnalyticAt ℝ ω 0 :=
  AnalyticAt.comp (f := point) (g := clock) (by rw [point_zero]; exact analytic_clock) point_analytic

theorem ω_expansion : Expansion 0 id 2 ω (fun _ => 1) := by
  obtain ⟨w,hw,he⟩ := pulled_Z
  refine ⟨fun x => -87*w x,analyticAt_const.mul hw,?_⟩
  filter_upwards [center_chart,he] with t ht hs
  rw [ω,ht.2.2,hs]
  ring

theorem g_expansion : Expansion 0 id 3 gh (fun x => 2*x+21*x^2) := by
  have h : Expansion 0 id 3 (fun x => Gcurve (χ x))
      (fun x => id x^1*(2+21*x)) := by
    refine pulled_G.congr (.of_forall fun _ => rfl) ?_
    filter_upwards with t
    simp only [id_eq]
    ring
  refine (h.divide_pow ω_expansion (by decide) analyticAt_id rfl (by fun_prop) analytic_ω
    (by decide)).congr ?_ ?_
  · filter_upwards [center_chart] with x hx
    change Gcurve (χ x) / ω x = speedG (point x)
    rw [speedG,hx.1]
    rfl
  filter_upwards with t
  simp only [id_eq]
  ring

theorem h_expansion : Expansion 0 id 9 hh (fun x => -gain*x^8) := by
  have h : Expansion 0 id 9 (fun x => Hcurve (χ x))
      (fun x => id x^8*(-gain)) := by
    refine pulled_H.congr (.of_forall fun _ => rfl) ?_
    filter_upwards with t
    rw [id_eq,mul_comm]
  refine (h.divide_pow ω_expansion (by decide) analyticAt_id rfl analyticAt_const analytic_ω
    (by decide)).congr ?_ ?_
  · filter_upwards [center_chart] with x hx
    change Hcurve (χ x) / ω x = speedH (point x)
    rw [speedH,hx.1]
    rfl
  filter_upwards with t
  rw [id_eq,mul_comm]

theorem ψ_deriv : Expansion 0 id 3 (deriv ψ) (fun x => 3*x+57*x^2) := by
  refine (Expansion.differentiate (n := 3) ψ_expansion (by fun_prop)).congr
    (.of_forall fun _ => rfl) ?_
  filter_upwards with x
  have h := hasDerivAt_id' x
  have hd := ((h.pow 2).const_mul (3/2)).add ((h.pow 3).const_mul 19)
  convert hd.deriv.trans (show _ = 3*x+57*x^2 from ?_) using 1
  norm_num
  ring

end Switching.Two.Affine.Flow
