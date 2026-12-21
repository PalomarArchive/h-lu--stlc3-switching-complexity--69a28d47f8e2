module
public import MCSSStatementBase

public import SharpProfiles

@[expose] public section

/-! Stability and equality for the scalar integral inequalities (2.7)
and (4.3). We allow derivatives only on the open interval, extending
the function (and, for the second inequality, its first derivative)
continuously to the endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Profile
open Set Filter MeasureTheory
open scoped Topology
variable {f g d p : ℝ → ℝ} {a b h u σ : ℝ}


def Fit (h : ℝ) (f p : ℝ → ℝ) (m : ℝ) : Prop :=
  m + (∫ t in (0:ℝ)..h, (f t-p t)^2) ≤ (∫ t in (0:ℝ)..h, (f t)^2) ∧
  m ≤ (∫ t in (0:ℝ)..h, (f t)^2) ∧
  ((∫ t in (0:ℝ)..h, (f t)^2) = m ↔ EqOn f p (Icc 0 h))

theorem fit_of_dual {A : ℝ → ℝ} {m : ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (Icc 0 h)) (hp : ContinuousOn p (Icc 0 h))
    (hA : ContinuousOn A (Icc 0 h)) (hd : ∀ t ∈ Ioo 0 h, HasDerivAt A (d t) t)
    (hle : ∀ t ∈ Ioo 0 h, d t ≤ (f t)^2-(f t-p t)^2)
    (hm : A h-A 0 = m) (hm' : (∫ t in (0:ℝ)..h, (p t)^2) = m) :
    Fit h f p m := by
  let E := fun t => (f t-p t)^2
  have hc : ContinuousOn E (Icc 0 h) := (hf.sub hp).pow 2
  have hi : IntervalIntegrable E volume 0 h := hc.intervalIntegrable_of_Icc hh.le
  have hn : 0 ≤ (∫ t in (0:ℝ)..h, E t) :=
    intervalIntegral.integral_nonneg hh.le (fun _ _ => sq_nonneg _)
  have hs : ContinuousOn (fun t => (f t)^2) (Icc 0 h) := hf.pow 2
  have he := integrate_above hh.le hA hd (hs.sub hc) hle
  rw [hm] at he
  change m ≤ (∫ t in (0:ℝ)..h, (f t)^2-E t) at he
  rw [intervalIntegral.integral_sub (hs.intervalIntegrable_of_Icc hh.le) hi] at he
  refine ⟨le_sub_iff_add_le.mp he,by linarith only [he,hn],?_⟩
  constructor
  · intro ht
    have h₀ : (∫ t in (0:ℝ)..h, E t) = 0 := by linarith only [ht,he,hn]
    have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hh.le
      (Eventually.of_forall fun _ => sq_nonneg _) hi).mp h₀
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hz
    have heq := Measure.eqOn_Icc_of_ae_eq volume hh.ne hz hc continuousOn_const
    intro t ht
    have ht' : (f t-p t)^2 = 0 := heq ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht')
  intro hq
  rw [← hm']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hh.le]
  exact fun _ ht => congrArg (·^2) (hq ht)


theorem linear_fit {A : ℝ} (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h))
    (hd : ∀ t ∈ Ioo 0 h, HasDerivAt f (g t) t)
    (ha : ∀ t ∈ Ioo 0 h, 0 ≤ A*(g t-A)) :
    Fit h f (linear A h) (A^2*h^3/12) := by
  let P := linear A h
  let W := lWeight A h
  let I := lSquare A h
  let L := fun t => I t+2*W t*(f t-P t)
  let R := fun t => (P t)^2+((2*P t)*(f t-P t)+2*W t*(g t-A))
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => (dl A h t).continuousAt
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun t => (dlw A h t).continuousAt
  have hI : Continuous I := continuous_iff_continuousAt.mpr fun t => (dls A h t).continuousAt
  have hL : ContinuousOn L (Icc 0 h) := by unfold L; fun_prop
  have hR (t : ℝ) (ht : t ∈ Ioo 0 h) : HasDerivAt L (R t) t :=
    (dls A h t).add (((dlw A h t).const_mul 2).mul ((hd t ht).sub (dl A h t)))
  refine fit_of_dual hh hf hP.continuousOn hL hR ?_ ?_ (lCost A h)
  · intro t ht
    have h₁ : (t-h/2)^2/2-h^2/8 ≤ 0 := by linarith only [width (Ioo_subset_Icc_self ht)]
    have hw : W t*(g t-A) ≤ 0 := by
      unfold W lWeight
      linarith only [mul_nonpos_of_nonpos_of_nonneg h₁ (ha t ht)]
    change R t ≤ (f t)^2-(f t-P t)^2
    unfold R
    linarith only [hw]
  unfold L I W lSquare lWeight
  ring

end Switching.Two.Profile
