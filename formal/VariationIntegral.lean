module
public import MCSSStatementBase

public import VariationOnPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Definite integration as a bounded operator on continuous paths. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Two.Variation
open Set Filter Metric MeasureTheory
open scoped Topology


abbrev UnitTime := ↥(Icc (0:ℝ) 1)
abbrev Curve (E : Type) [TopologicalSpace E] := C(UnitTime,E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat : E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun v => ContinuousMap.const _ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro v
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl)

@[simp] theorem flat_apply (v : E) (t : UnitTime) : flat v t = v := rfl

def extend (y : Curve E) (t : ℝ) := y (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
theorem extend_eq (y : Curve E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extend y t = y ⟨t,ht⟩ := by
  rw [extend,projIcc_of_mem _ ht]

omit [NormedSpace ℝ E] in
theorem extend_cont (y : Curve E) : Continuous (extend y) :=
  y.continuous.comp continuous_projIcc

variable [CompleteSpace E]

def total (y : Curve E) (t : ℝ) := ∫ u in (0:ℝ)..t, extend y u

theorem total_deriv (y : Curve E) (t : ℝ) : HasDerivAt (total y) (extend y t) t :=
  intervalIntegral.integral_hasDerivAt_right ((extend_cont y).intervalIntegrable _ _)
    ((extend_cont y).stronglyMeasurableAtFilter _ _) (extend_cont y).continuousAt

theorem total_cont (y : Curve E) : Continuous (total y) :=
  continuous_iff_continuousAt.mpr fun t => (total_deriv y t).continuousAt

def accumulate : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun t => total y t, (total_cont y).comp continuous_subtype_val⟩
      map_add' := by
        intro y z
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_add ((extend_cont y).intervalIntegrable _ _)
          ((extend_cont z).intervalIntegrable _ _)
      map_smul' := by
        intro c y
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_smul c (extend y) }
    1 (by
      intro y
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      change ‖total y t‖ ≤ ‖y‖
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ)) (f := extend y) (C := ‖y‖) (fun _ _ => y.norm_coe_le_norm _)
      rw [sub_zero,abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg y) t.property.2))

@[simp] theorem accumulate_apply (y : Curve E) (t : UnitTime) :
    accumulate y t = total y t := rfl


theorem accumulate_zero (P : E →L[ℝ] ℝ) {y : Curve E} (h : ∀ i, P (y i) = 0)
    (t : UnitTime) : P (accumulate y t) = 0 := by
  rw [accumulate_apply,total,← P.intervalIntegral_comp_comm ((extend_cont y).intervalIntegrable _ _)]
  simp [extend,h]

def tag : (ℝ × Curve E) →L[ℝ] Curve (ℝ × E) :=
  LinearMap.mkContinuous
    { toFun := fun x => (ContinuousMap.const _ x.1).prodMk x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro x
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
      intro i
      exact max_le_max le_rfl (x.2.norm_coe_le_norm i))

omit [CompleteSpace E] in
@[simp] theorem tag_apply (x : ℝ × Curve E) (i : UnitTime) : tag x i = (x.1,x.2 i) := rfl

omit [CompleteSpace E] in
theorem invertible_of_cube (P A : E →L[ℝ] E) (hp : ∀ x, P x = x-A x)
    (ha : ∀ x, A (A (A x)) = 0) : P.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.id ℝ E+A+A.comp A)
  · apply ContinuousLinearMap.ext
    intro x
    simp [hp,ha]
  apply ContinuousLinearMap.ext
  intro x
  simp [hp,ha]

end Switching.Two.Variation
