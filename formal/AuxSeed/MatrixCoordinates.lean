module

public import AuxSeed.MatrixPush

@[expose] public section

/-! Analytic transformations between the physical state and (x,η,w).
The x projection is unchanged and the vertical axis is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

def out := change ∘ chart_tangent.inv
def back := chart ∘ change_tangent.inv
def clock (p : State) := 1-87*(back p).2.2
def speedG (p : State) :=
  G (change_tangent.inv p).1 p.2.1 p.2.2 / clock p
def speedH (p : State) :=
  H (change_tangent.inv p).1 p.2.1 p.2.2 / clock p
def modes : Pair
  | false, _ => (-1,0,0)
  | true, p => (1,speedG p,speedH p)

theorem out_tangent : Tangent out := change_tangent.seq chart_tangent.inverse_tangent
theorem back_tangent : Tangent back := chart_tangent.seq change_tangent.inverse_tangent
@[simp] theorem out_zero : out 0 = 0 := out_tangent.zero
@[simp] theorem back_zero : back 0 = 0 := back_tangent.zero
@[simp] theorem clock_zero : clock 0 = 1 := by simp [clock]

theorem out_chart : ∀ᶠ p in 𝓝 (0:State), out (chart p) = change p := by
  filter_upwards [chart_tangent.left] with p hp
  simp [out,hp]

theorem back_change : ∀ᶠ p in 𝓝 (0:State), back (change p) = chart p := by
  filter_upwards [change_tangent.left] with p hp
  simp [back,hp]

theorem out_back : ∀ᶠ p in 𝓝 (0:State), out (back p) = p := by
  filter_upwards [change_tangent.right,change_tangent.inverse_tangent.tends.eventually out_chart]
    with p hp hh
  exact hh.trans hp

theorem back_out : ∀ᶠ p in 𝓝 (0:State), back (out p) = p := by
  filter_upwards [chart_tangent.right,chart_tangent.inverse_tangent.tends.eventually back_change]
    with p hp hh
  exact hh.trans hp

theorem fixed_x : ∀ᶠ p in 𝓝 (0:State), (out p).1 = p.1 ∧ (back p).1 = p.1 := by
  filter_upwards [chart_tangent.right,change_tangent.right] with p hp hq
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.fst hq
  exact ⟨h₁,h₂⟩

theorem fixed_axis : ∀ᶠ z in 𝓝 (0:ℝ), out (0,0,z) = (0,0,z) ∧ back (0,0,z) = (0,0,z) := by
  have ht : Tendsto (fun z : ℝ => ((0,0,z) : State)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun z : ℝ => ((0,0,z) : State)) by fun_prop).tendsto _
  filter_upwards [ht.eventually out_chart,ht.eventually back_change] with z hz hz'
  simpa [f] using And.intro hz hz'

theorem analytic_clock : AnalyticAt ℝ clock 0 :=
  analyticAt_const.sub (analyticAt_const.mul ((pz.analyticAt _).comp back_tangent.analytic))

theorem clock_pos : ∀ᶠ p in 𝓝 (0:State), 0 < clock p :=
  analytic_clock.continuousAt.eventually (lt_mem_nhds (show 0 < clock 0 by simp))

theorem analytic_speeds : AnalyticAt ℝ speedG 0 ∧ AnalyticAt ℝ speedH 0 := by
  have hv : AnalyticAt ℝ (fun p => (change_tangent.inv p).1) 0 :=
    (px.analyticAt _).comp change_tangent.inverse_analytic
  have hb : base (py 0) (pz 0) ≠ 0 := by norm_num [base,f]
  obtain ⟨_,hg,hh⟩ := analytic_rates hv (py.analyticAt 0) (pz.analyticAt 0) hb
  have hc : clock 0 ≠ 0 := by rw [clock_zero]; norm_num
  exact ⟨hg.div analytic_clock hc,hh.div analytic_clock hc⟩

theorem analytic_modes (i : Bool) : AnalyticAt ℝ (modes i) 0 := by
  cases i
  · exact analyticAt_const
  exact analyticAt_const.prod (analytic_speeds.1.prod analytic_speeds.2)

end ProofSeedSwitching.Two.Affine.Flow
