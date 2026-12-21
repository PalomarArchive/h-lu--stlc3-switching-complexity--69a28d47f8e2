module
public import MCSSStatementBase

public import MatrixHessian
public import AnalyticFactor

@[expose] public section

/-! The coordinates used in (2.1)–(2.3) of the paper. These definitions
speak in the active-time convention, before subtracting the curve.
The symbols ν and ν₁ refer to g(x,ψ(x))/ψ'(x), not to dx/dt. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology


































def projected : State →L[ℝ] State := px.prod (py.prod 0)

theorem vertical_division {A : State → ℝ} (h : AnalyticAt ℝ A 0) :
    ∃ B : State → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ p in 𝓝 (0:State),
      A p = A (p.1,p.2.1,0)+B p*p.2.2 := by
  have hL : ‖projected‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro p
    rw [one_mul]
    have hh := (box (a := p)).mp (le_refl ‖p‖)
    exact box.mpr ⟨hh.1,hh.2.1,by change |(0:ℝ)| ≤ ‖p‖; simp⟩
  have he : ‖((0,0,1):State)‖ ≤ 1 := by simp
  have hx (p : State) : p-projected p = p.2.2 • ((0,0,1):State) := by
    ext <;> simp [projected,px,py]
  obtain ⟨B,hB,hb⟩ := AnalyticDivision.factor h hL he hx
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with p hp
  rw [mul_comm]
  exact hp

theorem affine_normal : Normal Affine.fields modes out back clock g potential := by
  refine ⟨out_tangent,back_tangent,back_out,out_back,fixed_x,fixed_axis,analytic_clock,
    clock_zero,clock_pos,forward_equation,reverse_equation,matrix_clocks,analytic_modes,
    physicalG_analytic,physicalH_analytic,?_⟩
  obtain ⟨a,ha,he⟩ := vertical_division analytic_speeds.1
  obtain ⟨b,hb,hf⟩ := vertical_division analytic_speeds.2
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [he,hf] with p h₁ h₂
  intro u
  rw [normal_equation,h₁,h₂]
  rfl

theorem affine_data : Data g potential ψ 4 (3/2) (2/3) (-17/3) (3/2) (369589791/1120) := by
  refine ⟨le_rfl,by norm_num [mem_Ioo],ψ_analytic,?_,?_,speed_values,h_expansion,fixed_eta,?_⟩
  · refine (ψ_expansion.trim analyticAt_id (by decide : 3 ≤ 4)).chain
      ⟨fun _ => 19,analyticAt_const,?_⟩
    filter_upwards with t
    simp [mul_comm]
  · norm_num [g_slope.1,g_slope.2]
  rw [Affine.Flow.curvature]
  norm_num

end Switching.Two.Paper
