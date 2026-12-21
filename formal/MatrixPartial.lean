module
public import MCSSStatementBase

public import MatrixJet

@[expose] public section

/-! Partial derivatives on and near the optimizing curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

def dx (A : Plane → ℝ) (p : Plane) := fderiv ℝ A p (1,0)
def de (A : Plane → ℝ) (p : Plane) := fderiv ℝ A p (0,1)

theorem analytic_dx (h : AnalyticAt ℝ A p) : AnalyticAt ℝ (dx A) p :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).analyticAt _).comp h.fderiv

theorem analytic_de (h : AnalyticAt ℝ A p) : AnalyticAt ℝ (de A) p :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).analyticAt _).comp h.fderiv

theorem dx_deriv (h : AnalyticAt ℝ A (r,η)) :
    HasDerivAt (fun x => A (x,η)) (dx A (r,η)) r :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem de_deriv (h : AnalyticAt ℝ A (r,η)) :
    HasDerivAt (fun x => A (r,x)) (de A (r,η)) η :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt η
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

theorem joint_deriv {a b : ℝ} (h : AnalyticAt ℝ A (u r,v r))
    (hu : HasDerivAt u a r) (hv : HasDerivAt v b r) :
    HasDerivAt (fun x => A (u x,v x)) (a*dx A (u r,v r)+b*de A (u r,v r)) r := by
  have hh := h.differentiableAt.hasFDerivAt.comp_hasDerivAt r (hu.prodMk hv)
  have he : (a,b) = a • ((1,0):Plane)+b • ((0,1):Plane) := by ext <;> simp
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact hh

def height (p : Plane) := H₀ p.1 p.2
def along (r : ℝ) : Plane := (r,curve r)

theorem analytic_curve (r : ℝ) : AnalyticAt ℝ curve r := by unfold curve theta; fun_prop
theorem analytic_along (r : ℝ) : AnalyticAt ℝ along r :=
  (analyticAt_id (z := r)).prod (analytic_curve r)
@[simp] theorem curve_zero : curve 0 = 0 := by norm_num [curve,theta]
@[simp] theorem along_zero : along 0 = 0 := by simp [along]

theorem analytic_height : AnalyticAt ℝ height 0 := by
  have hu : AnalyticAt ℝ (@Prod.fst ℝ ℝ) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hv : AnalyticAt ℝ (@Prod.snd ℝ ℝ) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  exact (analytic_rates hu hv (analyticAt_const (v := 0)) (by norm_num [base,f])).2.2

theorem cancel_punctured (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (h : u =ᶠ[𝓝[≠] (0:ℝ)] v) : u =ᶠ[𝓝 (0:ℝ)] v := by
  have hlim := tendsto_nhds_unique (hu.tendsto.mono_left nhdsWithin_le_nhds)
    ((hv.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)
  rw [Filter.EventuallyEq,eventually_nhdsWithin_iff] at h
  filter_upwards [h] with x hx
  rcases eq_or_ne x 0 with rfl|hne
  · exact hlim
  exact hx hne

end Switching.Two.Affine.Flow
