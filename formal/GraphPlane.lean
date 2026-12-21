module
public import MCSSStatementBase

public import GraphAgreement

@[expose] public section

/-! Reparametrization of the analytic surface by (x,Y), with
Y = y+x²/2 as in the independent graph check. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def Y (q : State) := q.2.1+q.1^2/2
def G (j : Bool) (q : State) := (fields j q).2.1 + q.1*(fields j q).1
def Z (j : Bool) (q : State) := (fields j q).2.2
def state (p : Plane) := surface p.1 p.2
def xy (p : Plane) : Plane := ((state p).1,Y (state p))

theorem state_analytic (p : Plane) : AnalyticAt ℝ state p :=
  (analytic_chart (lift p)).comp (f := lift) (lift_analytic p)

@[simp] theorem state_zero : state 0 = 0 := chart_tangent.zero
@[simp] theorem xy_zero : xy 0 = 0 := by simp [xy,Y]

theorem Y_deriv {u : ℝ → State} {v : State} (h : HasDerivAt u v t) :
    HasDerivAt (Y ∘ u) (v.2.1 + (u t).1*v.1) t := by
  have h₁ := px.hasFDerivAt.comp_hasDerivAt t h
  have h₂ := py.hasFDerivAt.comp_hasDerivAt t h
  convert h₂.add ((h₁.pow 2).div_const 2) using 1
  · rfl
  change v.2.1+(u t).1*v.1 = v.2.1+((↑(2:ℕ) : ℝ)*(u t).1^(2-1)*v.1)/2
  norm_num
  ring

theorem xy_analytic (p : Plane) : AnalyticAt ℝ xy p := by
  have h := state_analytic p
  have hx := (px.analyticAt _).comp h
  have hy := (py.analyticAt _).comp h
  exact hx.prod (hy.add ((hx.pow 2).div (analyticAt_const (v := 2)) (by norm_num)))

theorem xy_line (v : Plane) : HasDerivAt (fun t : ℝ => xy (t • v)) v 0 := by
  have h : HasDerivAt (fun t : ℝ => t • lift v) (lift v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (lift v)
  have h' : HasDerivAt (fun t : ℝ => lift (t • v)) (lift v) 0 := by
    simpa only [lift,Prod.smul_mk,Prod.fst_smul,Prod.snd_smul,smul_zero] using! h
  have h₀ : HasFDerivAt chart (ContinuousLinearMap.id ℝ State) (lift ((0:ℝ) • v)) := by
    simpa using chart_tangent.deriv
  have hh : HasDerivAt (fun t : ℝ => state (t • v)) (lift v) 0 :=
    by have hd := h₀.comp_hasDerivAt 0 h'
       exact hd
  have hx := px.hasFDerivAt.comp_hasDerivAt 0 hh
  have hy := Y_deriv hh
  simp only [zero_smul,state_zero,Prod.fst_zero,zero_mul,add_zero] at hy
  exact hx.prodMk hy

theorem xy_tangent : Flow.Tangent xy := by
  refine ⟨xy_zero,xy_analytic _,?_⟩
  have h : fderiv ℝ xy 0 = ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext
    intro v
    have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have he := (xy_analytic ((0:ℝ) • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
    simpa using he.unique (xy_line v)
  rw [← h]
  exact (xy_analytic _).differentiableAt.hasFDerivAt

end Switching.Two.Affine.Graph
