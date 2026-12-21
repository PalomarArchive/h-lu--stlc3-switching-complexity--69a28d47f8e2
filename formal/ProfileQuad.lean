module
public import MCSSStatementBase

public import ProfileFit

@[expose] public section

/-! The sharp second-derivative inequality and the optimal translated
quadratic, with the full L² error to the extremizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Profile
open Set Filter MeasureTheory
open scoped Topology
variable {f g d p : ℝ → ℝ} {a b h u σ : ℝ}


theorem quadratic_fit {A : ℝ} (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h))
    (hg : ContinuousOn g (Icc 0 h))
    (hd : ∀ t ∈ Ioo 0 h, HasDerivAt f (g t) t)
    (hd' : ∀ t ∈ Ioo 0 h, HasDerivAt g (d t) t)
    (ha : ∀ t ∈ Ioo 0 h, 0 ≤ A*(d t-A)) :
    Fit h f (quadratic A h) (A^2*h^5/720) := by
  let P := quadratic A h
  let U := linear A h
  let W := qWeight A h
  let Q := fun t => qAnti A h t - qAnti A h 0
  let I := qSquare A h
  let L := fun t => I t+2*W t*(f t-P t)-2*Q t*(g t-U t)
  let R := fun t => (P t)^2+((2*P t)*(f t-P t)+2*W t*(g t-U t))-
    ((2*W t)*(g t-U t)+2*Q t*(d t-A))
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => (dq A h t).continuousAt
  have hU : Continuous U := continuous_iff_continuousAt.mpr fun t => (dl A h t).continuousAt
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun t => (dqw A h t).continuousAt
  have hI : Continuous I := continuous_iff_continuousAt.mpr fun t => (dqs A h t).continuousAt
  have hQ (t : ℝ) : HasDerivAt Q (W t) t := (dqa A h t).sub_const _
  have hQ' : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  have hL : ContinuousOn L (Icc 0 h) := by unfold L; fun_prop
  have hR (t : ℝ) (ht : t ∈ Ioo 0 h) : HasDerivAt L (R t) t :=
    ((dqs A h t).add (((dqw A h t).const_mul 2).mul ((hd t ht).sub (dq A h t)))).sub
      (((hQ t).const_mul 2).mul ((hd' t ht).sub (dl A h t)))
  refine fit_of_dual hh hf hP.continuousOn hL hR ?_ ?_ (qCost A h)
  · intro t ht
    have hq : Q t*(d t-A) = t^2*(h-t)^2/24*(A*(d t-A)) := by
      unfold Q qAnti
      ring
    have hs : 0 ≤ Q t*(d t-A) := by rw [hq]; exact mul_nonneg (by positivity) (ha t ht)
    change R t ≤ (f t)^2-(f t-P t)^2
    unfold R
    linarith only [hs]
  unfold L I W Q qSquare qWeight qAnti
  ring

end Switching.Two.Profile
