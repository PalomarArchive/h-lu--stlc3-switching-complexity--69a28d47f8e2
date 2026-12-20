import PaperShear
import TwoQuadratic

/-! The quadratic change of coordinates before subtracting ψ.
In these coordinates the entire w dependence is explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

namespace Quad
def P (x y : ℝ) := x^3+y^2
def g (x y : ℝ) := x+(x+y/2)^2
def H (x y : ℝ) := (y-x^2)^2-x*y^2+x^3*y+y^3/2-(P x y)^2/4
def B (p : State) := p.1+p.2.1-P p.1 p.2.1/2-p.2.2/4

def shift : Shear where
  S _ := 0
  H _ := 0
  P := P
  A x _ := 3*x^2
  B _ y := 2*y
  S0 := rfl
  P0 := by norm_num [P]
  cs := contDiff_const
  ch := contDiff_const
  cp := by unfold Function.uncurry P; fun_prop
  ca := by unfold Function.uncurry; fun_prop
  cb := by unfold Function.uncurry; fun_prop
  ds := by intro f t r _; simp; exact hasDerivAt_const _ _
  dp := by
    intro f g t r s hf hg
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! (hf.pow 3).add (hg.pow 2)

def modes := shift.normal Quadratic.fields (fun _ => 1)

theorem tangent : Affine.Flow.Tangent shift.out ∧ Affine.Flow.Tangent shift.back := by
  have hx : AnalyticAt ℝ (fun p : State => p.1) 0 := px.analyticAt _
  have hy : AnalyticAt ℝ (fun p : State => p.2.1) 0 := py.analyticAt _
  have hz : AnalyticAt ℝ (fun p : State => p.2.2) 0 := pz.analyticAt _
  refine shear_tangent ?_ ?_ ?_
  · unfold Shear.out
    simp only [shift,sub_zero,P]
    exact hx.prod (hy.prod (hz.sub ((hx.pow 3).add (hy.pow 2))))
  · unfold Shear.back
    simp only [shift,add_zero,P]
    exact hx.prod (hy.prod (hz.add ((hx.pow 3).add (hy.pow 2))))
  intro v
  simp [Shear.push,shift]

theorem minus (p : State) : modes false p = (-1,0,0) := by
  simp [modes,shift,Shear.normal,Shear.back,Shear.push,Quadratic.fields]

theorem plus (p : State) :
    modes true p = (1,g p.1 p.2.1,H p.1 p.2.1+B p*p.2.2) := by
  simp [modes,shift,Shear.normal,Shear.back,Shear.push,Quadratic.fields,g,H,B,P]
  ring

theorem rates (p : State) (u : ℝ) :
    act modes u p = (u,wt u*g p.1 p.2.1,wt u*(H p.1 p.2.1+B p*p.2.2)) := by
  ext <;> simp [act,plus,minus,wt]
  ring

theorem analytic_rates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} {q : E} (hx : AnalyticAt ℝ x q) (hy : AnalyticAt ℝ y q) :
    AnalyticAt ℝ (fun t => g (x t) (y t)) q ∧ AnalyticAt ℝ (fun t => H (x t) (y t)) q := by
  unfold g H P
  constructor <;> fun_prop

theorem analytic_B : AnalyticAt ℝ B 0 := by
  have hx : AnalyticAt ℝ (fun p : State => p.1) 0 := px.analyticAt _
  have hy : AnalyticAt ℝ (fun p : State => p.2.1) 0 := py.analyticAt _
  have hz : AnalyticAt ℝ (fun p : State => p.2.2) 0 := pz.analyticAt _
  exact ((hx.add hy).sub ((hx.pow 3).add (hy.pow 2)).div_const).sub hz.div_const

theorem analytic_modes (j : Bool) : AnalyticAt ℝ (modes j) 0 := by
  cases j
  · rw [show modes false = fun _ => (-1,0,0) from funext minus]
    exact analyticAt_const
  rw [show modes true = _ from funext plus]
  have h := analytic_rates (px.analyticAt 0) (py.analyticAt 0)
  exact analyticAt_const.prod (h.1.prod (h.2.add (analytic_B.mul (pz.analyticAt 0))))
end Quad

theorem quadratic_normal :
    Normal Quadratic.fields Quad.modes Quad.shift.out Quad.shift.back (fun _ => 1) Quad.g Quad.H := by
  have h := Quad.analytic_rates ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt 0)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt 0)
  refine ⟨Quad.tangent.1,Quad.tangent.2,.of_forall Quad.shift.back_out,.of_forall Quad.shift.out_back,
    .of_forall fun _ => ⟨rfl,rfl⟩,.of_forall fun z => ⟨Quad.shift.out_axis z,Quad.shift.back_axis z⟩,
    analyticAt_const,rfl,.of_forall fun _ => one_pos,
    .of_forall (shear_push _ _),.of_forall (shear_pull _ _),
    Quad.shift.clocks (fun j => (Quadratic.analytic j _).contDiffAt) contDiff_const rfl,
    Quad.analytic_modes,h.1,h.2,fun _ => 0,Quad.B,analyticAt_const,Quad.analytic_B,?_⟩
  filter_upwards with p
  intro u
  simp only [Quad.rates,zero_mul,add_zero]

end Switching.Two.Paper
