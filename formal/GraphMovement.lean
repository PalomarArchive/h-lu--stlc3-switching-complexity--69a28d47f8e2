module
public import MCSSStatementBase

public import PaperArc
public import PaperShear

@[expose] public section

/-! Independent graph check in Appendix B. Evaluate the polynomial
change of coordinates on the exact matrix surface. The signed
parameter r is a spatial coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def trace (p : Plane) := coord.out (surface p.1 p.2)
def raw := coord.normal fields (fun _ => 1)
def rate (p : Plane) := -raw false (trace p)
def gap (r η : ℝ) := (trace (r,η)).2.2

theorem P_initial (η : ℝ) : P 0 η = f η := by
  norm_num [P,f]
  ring

@[simp] theorem start (η : ℝ) : trace (0,η) = (0,η,0) := by
  simp [trace,surface,Shear.out,coord,S,P_initial]
@[simp] theorem trace_zero : trace 0 = 0 := start 0

theorem surface_deriv (r η : ℝ) :
    HasDerivAt (fun t => surface t η) (-fields false (surface r η)) r := by
  let h : ℝ → State := fun t => (t,η,0)
  have hh : HasDerivAt h (1,0,0) r :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have h₁ := (analytic_chart (h r)).differentiableAt.hasFDerivAt.comp_hasDerivAt r hh
  have h₂ : fderiv ℝ chart (h r) (-1,0,0) = fields false (surface r η) := by
    rw [chart_action]
    simp only [h,speed,minus_column]
    rfl
  rw [show ((1,0,0):State) = -((-1,0,0):State) by simp,map_neg,h₂] at h₁
  exact h₁

theorem trace_deriv (r η : ℝ) : HasDerivAt (fun t => trace (t,η)) (rate (r,η)) r := by
  have hh := coord.push_deriv (surface_deriv r η)
  have he : rate (r,η) = coord.push (trace (r,η)) (-fields false (surface r η)) := by
    simp [rate,raw,Shear.normal,trace,Shear.push]
    constructor <;> ring
  rw [he]
  exact hh

theorem gap_deriv (r η : ℝ) :
    HasDerivAt (fun t => gap t η) (rate (r,η)).2.2 r :=
  pz.hasFDerivAt.comp_hasDerivAt r (trace_deriv r η)

theorem raw_smooth : ContDiffAt ℝ 1 (raw false) 0 :=
  coord.smooth_normal (fun i => (analytic i _).contDiffAt) contDiff_const rfl _

theorem trace_smooth : ContDiffAt ℝ 1 trace 0 :=
  coord.out_smooth.contDiffAt.comp (0:Plane)
    ((analytic_chart (lift 0)).contDiffAt.comp (0:Plane) (lift_analytic 0).contDiffAt)

theorem rate_smooth : ContDiffAt ℝ 1 rate 0 := by
  have ha : ContDiffAt ℝ 1 (raw false) (trace 0) := trace_zero.symm ▸ raw_smooth
  exact (ha.comp (0:Plane) trace_smooth).neg

theorem rate_origin : (rate 0).2.1 = 0 := by
  simp [rate,raw,Shear.normal,Shear.push,fields,coord,Affine.H]

theorem raw_minus (x e : ℝ) : (raw false (x,e,0)).2.2 = wm x e := by
  simp only [raw,Shear.normal,Shear.push,Shear.back,fields,zero_add,inv_one,one_smul]
  simp only [coord,wm,em,den]
  ring

theorem raw_plus (x e : ℝ) : (raw true (x,e,0)).2.2 = wp x e := by
  simp only [raw,Shear.normal,Shear.push,Shear.back,fields,zero_add,inv_one,one_smul]
  simp only [coord,wp,ep,den]
  ring

end Switching.Two.Affine.Graph
