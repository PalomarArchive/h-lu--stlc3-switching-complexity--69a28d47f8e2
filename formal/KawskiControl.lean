module
public import MCSSStatementBase

public import KawskiExact
public import MeanDriven

@[expose] public section

/-! The signed-input formulation, exact-time approximation and
small-time local controllability by the two endpoint fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

open MeasureTheory

def D (A T : ℝ) : Set Four := {q | ∃ (u : ℝ → ℝ) (f : ℝ → Four),
  AEMeasurable u (volume.restrict (Icc 0 T)) ∧
  (∀ᵐ r ∂volume.restrict (Icc 0 T), |u r| ≤ A) ∧
  ContinuousOn f (Icc 0 T) ∧ f 0 = 0 ∧ f T = q ∧
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    f b - f a = ∫ r in a..b, rhs (u r) (f r)}

lemma pair_cont (A : ℝ) (i) : Continuous (pair A i) := by
  have h : Continuous drift := continuous_iff_continuousAt.mpr fun q => (drift_analytic q).continuousAt
  exact h.add (continuous_const (y := (if i then A else -A) • g 0))

lemma D_eq (ha : 0 < A) (T : ℝ) : D A T = measurableEnds (pair A) T := by
  ext q
  constructor
  · rintro ⟨u,f,hu,hb,hf,h₀,hT,hi⟩
    refine ⟨fun r => (1+u r/A)/2,f,(aemeasurable_const.add
      (hu.div_const _)).div_const _,hb.mono (fun _ h => weight ha h),hf,h₀,hT,?_⟩
    intro a b h₁ h₂ h₃
    rw [hi _ _ h₁ h₂ h₃]
    apply intervalIntegral.integral_congr
    intro r _
    rw [Relax.velocity,velocity_eq]
    rw [show (2*((1+u r/A)/2)-1)*A = u r by field_simp; ring]
  rintro ⟨u,f,hu,hb,hf,h₀,hT,hi⟩
  refine ⟨fun r => (2*u r-1)*A,f,((aemeasurable_const.mul hu).sub
    aemeasurable_const).mul_const _,?_,hf,h₀,hT,?_⟩
  · filter_upwards [hb] with r hr
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_left ha.le (abs_le.mpr
      ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  intro a b h₁ h₂ h₃
  rw [hi _ _ h₁ h₂ h₃]
  exact intervalIntegral.integral_congr fun r _ => velocity_eq _ _ _

theorem prescribed_time (ha : 0 < A) (ht : 0 < T) : (0:Four) ∈ interior (D A T) := by
  rw [D_eq ha]
  exact interior_mono (pc_measurable (pair_cont A)) (at_time ha ht)

theorem approximation :
    ∀ᶠ S in 𝓝[>] (0:ℝ), D 1 S ⊆ closure (exactTime fields S) := by
  simp_rw [D_eq zero_lt_one,pair_one]
  exact measurable_approx (fun i => continuous_iff_continuousAt.mpr
    fun q => (analytic i q).continuousAt) (fun i => analytic i _)

theorem interior_recovery : ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ S : ℝ, 0 < S → S < T →
    interior (D 1 S) ⊆ all fields T := by
  simp_rw [D_eq zero_lt_one,pair_one]
  exact measurable_interior (fun i => continuous_iff_continuousAt.mpr
    fun q => (analytic i q).continuousAt) (fun i => analytic i _) near_zero

theorem two_field_stlc : Low.STLC fields := by
  intro T ht
  obtain ⟨t,ht₀,ht₁,hh⟩ := tiny ((Two.small_lt ht).and interior_recovery)
  have hs := hh (t/2) (half_pos ht₀) (half_lt_self ht₀)
  have he : interior (D 1 (t/2)) ⊆ all fields T := by
    intro q hq
    obtain ⟨w,hl,hw⟩ := hs hq
    exact ⟨w,hl,hw.trans ht₁⟩
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (isOpen_interior.mem_nhds (prescribed_time zero_lt_one (half_pos ht₀))) he)

end Switching.Access.Kawski
