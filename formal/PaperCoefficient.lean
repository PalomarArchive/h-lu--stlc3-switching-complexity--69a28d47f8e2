module
public import MCSSStatementBase

public import PaperDrift

@[expose] public section

/-! The literal transverse average used in the integrating factor of
(2.6). The analytic extension also covers zero error. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
open MeasureTheory
variable {b h s t x e y u r K L : ℝ} {X E : ℝ → ℝ} {p : Plane}


def coefficient (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (p : Plane) :=
  ∫ t in (0:ℝ)..1, deriv (g p.1) (ψ p.1+t*p.2)

theorem transverse_line (ha : AnalyticAt ℝ (Function.uncurry g) 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    ∀ᶠ p in 𝓝 (0:Plane), ∀ t ∈ Icc (0:ℝ) 1,
      AnalyticAt ℝ (Function.uncurry g) (p.1,ψ p.1+t*p.2) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha.eventually_analyticAt
  have hv : Tendsto (fun p : Plane => ψ p.1) (𝓝 0) (𝓝 0) :=
    (show Tendsto ψ (𝓝 0) (𝓝 0) by simpa only [hz] using hp.continuousAt.tendsto).comp
      continuousAt_fst.tendsto
  filter_upwards [Metric.closedBall_mem_nhds (0:Plane) (half_pos hr),
    hv.eventually (Metric.closedBall_mem_nhds (0:ℝ) (half_pos hr))] with p hp' hψ
  intro t ht
  have hh := mem_closedBall_zero_iff.mp hp'
  have he : |ψ p.1| ≤ r/2 := mem_closedBall_zero_iff.mp hψ
  refine hb (mem_closedBall_zero_iff.mpr (norm_prod_le_iff.mpr
    ⟨(norm_fst_le p).trans (hh.trans (half_le_self hr.le)),?_⟩))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht.1]
  have hu : |p.2| ≤ r/2 := (norm_snd_le p).trans hh
  linarith only [he,hu,mul_le_of_le_one_left (abs_nonneg p.2) ht.2]

theorem transverse_eq (ha : AnalyticAt ℝ (Function.uncurry g) 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    ∀ᶠ p in 𝓝 (0:Plane), g p.1 (ψ p.1+p.2)-g p.1 (ψ p.1) = coefficient g ψ p*p.2 := by
  filter_upwards [transverse_line ha hp hz] with p h
  let a := fun t : ℝ => ψ p.1+t*p.2
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (g p.1) (de (Function.uncurry g) (p.1,a t)) (a t) := de_deriv (h t ht)
  have hc : ContinuousOn (fun t => deriv (g p.1) (a t)) (Icc (0:ℝ) 1) := by
    have h₁ : ContinuousOn (fun t => de (Function.uncurry g) (p.1,a t)) (Icc (0:ℝ) 1) :=
      fun t ht => ((analytic_de (h t ht)).continuousAt.comp (f := fun t => (p.1,a t))
        (by unfold a; fun_prop)).continuousWithinAt
    exact h₁.congr fun t ht => (hd t ht).deriv
  have h₀ : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (g p.1 ∘ a) (deriv (g p.1) (a t)*p.2) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h₁ : HasDerivAt a p.2 t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const p.2).const_add (ψ p.1))
    exact (hd t ht).differentiableAt.hasDerivAt.comp t h₁
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt h₀
    ((hc.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_mul_const] at hi
  simpa only [a,Function.comp_apply,zero_mul,one_mul,add_zero,coefficient] using hi.symm

theorem coefficient_analytic (ha : AnalyticAt ℝ (Function.uncurry g) 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) : AnalyticAt ℝ (coefficient g ψ) 0 := by
  obtain ⟨C,hC,h⟩ := shifted_taylor ha hp hz
  have hx : AnalyticAt ℝ (@Prod.fst ℝ ℝ) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hy : AnalyticAt ℝ (@Prod.snd ℝ ℝ) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hg : AnalyticAt ℝ (fun p : Plane => (p.1,ψ p.1)) 0 :=
    hx.prod (AnalyticAt.comp (f := @Prod.fst ℝ ℝ) hp hx)
  have hv : AnalyticAt ℝ (fun p : Plane => de (Function.uncurry g) (p.1,ψ p.1)) 0 :=
    AnalyticAt.comp (g := de (Function.uncurry g)) (f := fun p : Plane => (p.1,ψ p.1))
      (by simp [hz]; exact analytic_de ha) hg
  apply (hv.add (hy.mul hC)).congr
  filter_upwards [h,transverse_eq ha hp hz,transverse_line ha hp hz] with p ht he hl
  have h₀ := hl 0 (left_mem_Icc.mpr zero_le_one)
  rw [zero_mul,add_zero] at h₀
  have hd : deriv (g p.1) (ψ p.1) = de (Function.uncurry g) (p.1,ψ p.1) :=
    (de_deriv h₀).deriv
  change de (Function.uncurry g) (p.1,ψ p.1)+p.2*C p = _
  rw [← hd]
  by_cases h₂ : p.2 = 0
  · simp [coefficient,h₂]
  apply mul_right_cancel₀ h₂
  linarith only [ht,he]

end Switching.Two.Paper
