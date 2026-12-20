import MatrixHessian
import AnalyticFactor

/-! The coordinates used in (2.1)–(2.3) of the paper. These definitions
speak in the active-time convention, before subtracting the curve.
The symbols ν and ν₁ refer to g(x,ψ(x))/ψ'(x), not to dx/dt. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

structure Normal (F M : Pair) (φ ξ : State → State) (ω : State → ℝ)
    (g H : ℝ → ℝ → ℝ) : Prop where
  out : Affine.Flow.Tangent φ
  back : Affine.Flow.Tangent ξ
  left : ∀ᶠ q in 𝓝 (0:State), ξ (φ q) = q
  right : ∀ᶠ q in 𝓝 (0:State), φ (ξ q) = q
  abscissa : ∀ᶠ q in 𝓝 (0:State), (φ q).1 = q.1 ∧ (ξ q).1 = q.1
  axis : ∀ᶠ z in 𝓝 (0:ℝ), φ (0,0,z) = (0,0,z) ∧ ξ (0,0,z) = (0,0,z)
  clock : AnalyticAt ℝ ω 0
  unit : ω 0 = 1
  positive : ∀ᶠ p in 𝓝 (0:State), 0 < ω p
  push : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ φ p (F j p) = ω (φ p) • M j (φ p)
  pull : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ ξ p (ω p • M j p) = F j (ξ p)
  accuracy : Accurate F M φ ∧ Accurate M F ξ
  smooth : ∀ j, AnalyticAt ℝ (M j) 0
  horizontal : AnalyticAt ℝ (Function.uncurry g) 0
  vertical : AnalyticAt ℝ (Function.uncurry H) 0
  rates : ∃ a b : State → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧
    ∀ᶠ p in 𝓝 (0:State), ∀ u, act M u p =
      (u,wt u*(g p.1 p.2.1 + a p*p.2.2),wt u*(H p.1 p.2.1 + b p*p.2.2))

structure Data (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  order : 4 ≤ k
  signs : 0 < c ∧ ν ∈ Ioo (0:ℝ) 1 ∧ ν₁ ≠ 0 ∧ 0 < β ∧ 0 < d
  curve : AnalyticAt ℝ ψ 0
  leading : Expansion 0 id 3 ψ (fun x => c*x^2)
  slope : g 0 0 = 0 ∧ deriv (fun x => g x 0) 0 = 2*c*ν
  speed : Affine.Flow.Speed (fun x => g x (ψ x)) (deriv ψ) ν ν₁
  value : Expansion 0 id (2*k+1) (fun x => H x (ψ x)) (fun x => -d*x^(2*k))
  minimum : Expansion 0 id (k+1) (fun x => deriv (H x) (ψ x)) (fun _ => 0)
  curvature : deriv (deriv (H 0)) 0 = 2*β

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
