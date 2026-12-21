module
public import MCSSStatementBase

public import PaperCoordinates
public import ClockModels

@[expose] public section

/-! Coordinate changes without a time rescaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

variable {F : Pair} {q v : State} {S : Shear}

theorem out_deriv (S : Shear) (q v : State) :
    fderiv ℝ S.out q v = S.push (S.out q) v := by
  have h := S.push_deriv (line_deriv q v)
  have h' := (S.out_smooth.differentiable (by decide) (q+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
    (line_deriv q v)
  simpa using h'.unique h

theorem back_deriv (S : Shear) (q v : State) :
    fderiv ℝ S.back q (S.push q v) = v := by
  have hp := S.back_deriv (v := v) (r := 1) (f := fun t : ℝ => q+t • S.push q v)
    (t := 0) (by simpa using line_deriv q (S.push q v))
  have h := (S.back_smooth.differentiable (by decide) (q+(0:ℝ) • S.push q v)).hasFDerivAt.comp_hasDerivAt 0
    (line_deriv q (S.push q v))
  simpa using h.unique hp

theorem shear_tangent (h₁ : AnalyticAt ℝ S.out 0) (h₂ : AnalyticAt ℝ S.back 0)
    (hp : ∀ v : State, S.push 0 v = v) :
    Affine.Flow.Tangent S.out ∧ Affine.Flow.Tangent S.back := by
  refine ⟨⟨S.out_zero,h₁,?_⟩,⟨S.back_zero,h₂,?_⟩⟩
  · have hd : fderiv ℝ S.out 0 = ContinuousLinearMap.id ℝ State := by
      apply ContinuousLinearMap.ext
      intro v
      rw [out_deriv,S.out_zero,hp]
      rfl
    rw [← hd]
    exact h₁.differentiableAt.hasFDerivAt
  have hd : fderiv ℝ S.back 0 = ContinuousLinearMap.id ℝ State := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [hp] using! back_deriv S 0 v
  rw [← hd]
  exact h₂.differentiableAt.hasFDerivAt

theorem shear_push (S : Shear) (F : Pair) (q : State) (j : Bool) :
    fderiv ℝ S.out q (F j q) =
      (1:ℝ) • S.normal F (fun _ => 1) j (S.out q) := by
  simp [out_deriv,Shear.normal]

theorem shear_pull (S : Shear) (F : Pair) (q : State) (j : Bool) :
    fderiv ℝ S.back q ((1:ℝ) • S.normal F (fun _ => 1) j q) = F j (S.back q) := by
  simp [Shear.normal,back_deriv]

end Switching.Two.Paper
