module
public import MCSSStatementBase

public import FourTrace

@[expose] public section

/-! Exact integrals of the cubic cost and quintic gain on the
trajectory defined by the ODE. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

open MeasureTheory

theorem cost_piece (j : Mode) (a : State) (h : ℝ) :
    (∫ t in (0:ℝ)..h, 12*(flow j a t).1^2) = xCost j.1 a.1 h := by
  have h₀ (t : ℝ) : HasDerivAt (fun s => (flow j a s).1) (sgn j.1) t :=
    (flow_derivative j a t).fst
  have h₁ (t : ℝ) : HasDerivAt (xCost j.1 a.1) (12*(flow j a t).1^2) t := by
    convert ((((h₀ t).pow 3).sub_const (a.1^3)).const_mul (4*sgn j.1)) using 1
    · rfl
    cases j.1 <;> norm_num [sgn] <;> ring
  have h₂ : Continuous (fun t => 12*(flow j a t).1^2) := by unfold flow; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₁ t) (h₂.intervalIntegrable _ _)]
  simp [xCost]

theorem gain_piece (j : Mode) (a : State) (h : ℝ) :
    (∫ t in (0:ℝ)..h, 80*(flow j a t).2.1^4) = yGain j.2 a.2.1 h := by
  have h₀ (t : ℝ) : HasDerivAt (fun s => (flow j a s).2.1) (sgn j.2) t :=
    (flow_derivative j a t).snd.fst
  have h₁ (t : ℝ) : HasDerivAt (yGain j.2 a.2.1) (80*(flow j a t).2.1^4) t := by
    convert ((((h₀ t).pow 5).sub_const (a.2.1^5)).const_mul (16*sgn j.2)) using 1
    · rfl
    cases j.2 <;> norm_num [sgn] <;> ring
  have h₂ : Continuous (fun t => 80*(flow j a t).2.1^4) := by unfold flow; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₁ t) (h₂.intervalIntegrable _ _)]
  simp [yGain]

theorem cost_integral (hw : Positive w) (a : State) :
    (∫ t in (0:ℝ)..duration w, 12*(track w a t).1^2) = cost w a.1 := by
  induction w generalizing a with
  | nil => simp [duration,cost]
  | cons d w ih =>
    rw [track_integral (φ := fun q => 12*q.1^2) (by fun_prop) hw,
      cost_piece,ih (positive_cons.mp hw).2,cost]
    rfl

theorem gain_integral (hw : Positive w) (a : State) :
    (∫ t in (0:ℝ)..duration w, 80*(track w a t).2.1^4) = gain w a.2.1 := by
  induction w generalizing a with
  | nil => simp [duration,gain]
  | cons d w ih =>
    rw [track_integral (φ := fun q => 80*q.2.1^4) (by fun_prop) hw,
      gain_piece,ih (positive_cons.mp hw).2,gain]
    rfl

end Switching.Four
