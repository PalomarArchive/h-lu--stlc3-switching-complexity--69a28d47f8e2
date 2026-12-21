module
public import MCSSStatementBase

public import MatrixRadial

@[expose] public section

/-! A local analytic inverse tangent to the identity, used both for
the three-coordinate change and for the parameter of the curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F I : E → E}






namespace Tangent
variable (h : Tangent F)









theorem left : ∀ᶠ x in 𝓝 (0:E), h.inv (F x) = x := h.strict.eventually_left_inverse

theorem right : ∀ᶠ x in 𝓝 (0:E), F (h.inv x) = x := by
  have hh := h.strict.eventually_right_inverse
  rw [h.zero] at hh
  exact hh

@[simp] theorem inv_zero : h.inv 0 = 0 := by
  simpa only [h.zero] using h.left.self_of_nhds

theorem inverse_analytic : AnalyticAt ℝ h.inv 0 := by
  let L := h.strict.toOpenPartialHomeomorph F
  have hx : (0:E) ∈ L.source := h.strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := h.analytic
  have hh : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    (continuousMultilinearCurryFin1 ℝ E E).eq_symm_apply.mpr (hp.hasFDerivAt.unique h.deriv)
  have hs := (L.hasFPowerSeriesAt_symm hx hp hh).analyticAt
  have hz : L 0 = 0 := h.zero
  rw [hz] at hs
  exact hs

theorem inverse_tangent : Tangent h.inv := by
  refine ⟨h.inv_zero,h.inverse_analytic,?_⟩
  have hd := h.strict.to_localInverse.hasFDerivAt
  rw [h.zero] at hd
  exact hd

omit [CompleteSpace E] in
include h in
theorem seq (hI : Tangent I) : Tangent (F ∘ I) := by
  refine ⟨by simp [h.zero,hI.zero],?_,?_⟩
  · exact AnalyticAt.comp (g := F) (f := I) (by rw [hI.zero]; exact h.analytic) hI.analytic
  have hh : HasFDerivAt F (ContinuousLinearMap.id ℝ E) (I 0) := by rw [hI.zero]; exact h.deriv
  exact hh.comp 0 hI.deriv

omit [CompleteSpace E] in
include h in
theorem tends : Tendsto F (𝓝 (0:E)) (𝓝 0) := by
  simpa only [h.zero] using h.analytic.continuousAt.tendsto

end Tangent

end Switching.Two.Affine.Flow
