module
public import MCSSStatementBase

public import MatrixCoordinates

@[expose] public section

/-! The exact rectification and common positive clock, for every
constant control value. Both directions are local identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

theorem change_velocities : ∀ᶠ p in 𝓝 (0:State), ∀ j,
    fderiv ℝ change p (flowFields j p) = clock (change p) • modes j (change p) := by
  have h₀ := analytic_base (py.analyticAt 0) (pz.analyticAt 0)
  filter_upwards [back_change,change_tangent.left,change_tangent.tends.eventually clock_pos,
    h₀.continuousAt.eventually_ne (show base (py 0) (pz 0) ≠ 0 by norm_num [base,f])]
      with p hb hl hc hd
  have h : clock (change p) = 1-87*(chart p).2.2 := by rw [clock,hb]
  obtain ⟨hm,hp⟩ := push_change p hd
  intro j
  cases j
  · rw [hm,← h]
    simp [modes]
  rw [hp,← h]
  simp only [modes,speedG,speedH,hl,Prod.smul_mk,smul_eq_mul,mul_one,
    mul_div_cancel₀ _ hc.ne']
  rfl

theorem local_base : ∀ᶠ p in 𝓝 (0:State), base p.2.1 p.2.2 ≠ 0 :=
  (analytic_base (py.analyticAt 0) (pz.analyticAt 0)).continuousAt.eventually_ne
    (show base (py 0) (pz 0) ≠ 0 by norm_num [base,f])

theorem forward_equation : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ out p (fields j p) =
    clock (out p) • modes j (out p) := by
  have ho : out ∘ chart =ᶠ[𝓝 (0:State)] change := out_chart
  have hs : ∀ᶠ t in 𝓝 (0:State), ∀ j, fderiv ℝ out (chart t) (fields j (chart t)) =
      clock (out (chart t)) • modes j (out (chart t)) := by
    filter_upwards [ho.fderiv (𝕜 := ℝ),out_chart,local_base,change_velocities,
      chart_tangent.tends.eventually out_tangent.analytic.eventually_analyticAt]
      with q hd he hb hv ha
    have h := (ha.differentiableAt.hasFDerivAt.comp q
      (analytic_chart q).differentiableAt.hasFDerivAt).fderiv
    rw [h] at hd
    intro j
    rw [← push j q hb,he,← hv j,← hd]
    rfl
  filter_upwards [chart_tangent.right,chart_tangent.inverse_tangent.tends.eventually hs] with p he h
  rw [he] at h
  exact h

theorem reverse_equation : ∀ᶠ p in 𝓝 (0:State), ∀ j,
    fderiv ℝ back p (clock p • modes j p) = fields j (back p) := by
  have ho : back ∘ change =ᶠ[𝓝 (0:State)] chart := back_change
  have hs : ∀ᶠ t in 𝓝 (0:State), ∀ j,
      fderiv ℝ back (change t) (clock (change t) • modes j (change t)) = fields j (back (change t)) := by
    filter_upwards [ho.fderiv (𝕜 := ℝ),back_change,local_base,change_velocities,
      change_tangent.tends.eventually back_tangent.analytic.eventually_analyticAt]
      with q hd he hb hv ha
    have h := (ha.differentiableAt.hasFDerivAt.comp q
      (analytic_change q).differentiableAt.hasFDerivAt).fderiv
    rw [h] at hd
    intro j
    rw [← hv j,he,← push j q hb,← hd]
    rfl
  filter_upwards [change_tangent.right,change_tangent.inverse_tangent.tends.eventually hs] with p he h
  rw [he] at h
  exact h

end Switching.Two.Affine.Flow
