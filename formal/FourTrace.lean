module
public import MCSSStatementBase

public import PhysicalFourLaw

@[expose] public section

/-! The full-time trajectory of a given word, without any change
of duration or of controls. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

open MeasureTheory

def track : Word → State → ℝ → State
  | [], a, _ => a
  | d::w, a, t => if t ≤ d.2 then flow d.1 a t
    else track w (flow d.1 a d.2) (t-d.2)

theorem track_zero (hw : Positive w) (a : State) : track w a 0 = a := by
  cases w with
  | nil => rfl
  | cons d w => rw [track,ite_eq_left (positive_cons.mp hw).1.le,flow_zero]

theorem track_first (w : Word) (a : State) (ht : t ≤ d.2) :
    track (d::w) a t = flow d.1 a t := by rw [track,ite_eq_left ht]

theorem track_tail (hw : Positive w) (a : State) (ht : d.2 ≤ t) :
    track (d::w) a t = track w (flow d.1 a d.2) (t-d.2) := by
  rcases ht.eq_or_lt with rfl|h
  · rw [track_first _ _ le_rfl,sub_self,track_zero hw]
  rw [track,ite_eq_right (not_le.mpr h)]

theorem track_finish (hw : Positive w) (a : State) :
    track w a (duration w) = run w a := by
  induction w generalizing a with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨_,hw⟩ := positive_cons.mp hw
    rw [duration,track_tail hw _ (le_add_of_nonneg_right (duration_nonneg hw)),
      add_sub_cancel_left,ih hw,run]

theorem track_continuous (hw : Positive w) (a : State) : Continuous (track w a) := by
  induction w generalizing a with
  | nil => exact continuous_const
  | cons d w ih =>
    obtain ⟨_,hw⟩ := positive_cons.mp hw
    have h₁ : Continuous (flow d.1 a) :=
      continuous_iff_continuousAt.mpr (fun t => (flow_derivative d.1 a t).continuousAt)
    have h₂ : Continuous (fun t => track w (flow d.1 a d.2) (t-d.2)) :=
      (ih hw _).comp (continuous_id'.sub continuous_const)
    have h₃ : ContinuousOn (track (d::w) a) (Iic d.2) :=
      h₁.continuousOn.congr (fun _ ht => track_first w a ht)
    have h₄ : ContinuousOn (track (d::w) a) (Ici d.2) :=
      h₂.continuousOn.congr (fun _ ht => track_tail hw a ht)
    rw [← continuousOn_univ,← Iic_union_Ici (a := d.2)]
    exact h₃.union_of_isClosed h₄ isClosed_Iic isClosed_Ici

theorem track_integral {φ : State → ℝ} (hφ : Continuous φ) (hw : Positive (d::w)) (a : State) :
    (∫ t in (0:ℝ)..duration (d::w), φ (track (d::w) a t)) =
      (∫ t in (0:ℝ)..d.2, φ (flow d.1 a t)) +
      ∫ t in (0:ℝ)..duration w, φ (track w (flow d.1 a d.2) t) := by
  have hc : Continuous (fun t => φ (track (d::w) a t)) := hφ.comp (track_continuous hw a)
  obtain ⟨hd,hw⟩ := positive_cons.mp hw
  rw [duration,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 d.2)
    (hc.intervalIntegrable d.2 (d.2+duration w))]
  apply congrArg₂ (·+·)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.le]
    intro t ht
    exact congrArg φ (track_first w a ht.2)
  have h := intervalIntegral.integral_comp_sub_right (a := d.2) (b := d.2+duration w)
    (fun t => φ (track w (flow d.1 a d.2) t)) d.2
  rw [sub_self,add_sub_cancel_left] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (le_add_of_nonneg_right (duration_nonneg hw))]
  intro t ht
  exact congrArg φ (track_tail hw a ht.1)

end Switching.Four
