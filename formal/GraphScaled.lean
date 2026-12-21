module
public import MCSSStatementBase

public import GraphDivision

@[expose] public section

/-! The graph remainder has a joint analytic coefficient, after the
substitution Y = center x + x² t. This permits differentiation in t. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def scale (p : Plane) : Plane := (p.1,center p.1+p.1^2*p.2)
def node (x : ℝ) := (x,center x)
def difference (p : Plane) := solution p-polynomial p

@[simp] theorem scale_zero : scale 0 = 0 := by simp [scale]
@[simp] theorem node_zero : node 0 = 0 := by simp [node]
@[simp] theorem scale_slice (x : ℝ) : scale (x,0) = node x := by simp [scale,node]

theorem polynomial_analytic (p : Plane) : AnalyticAt ℝ polynomial p := by
  have h {X E : Plane → ℝ} (hX : AnalyticAt ℝ X p) (hE : AnalyticAt ℝ E p) :
      AnalyticAt ℝ (fun p => P (X p) (E p)) p := by
    unfold P
    fun_prop
  have hx : AnalyticAt ℝ (@Prod.fst ℝ ℝ) p := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hy : AnalyticAt ℝ (@Prod.snd ℝ ℝ) p := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  exact h hx (hy.sub ((show AnalyticAt ℝ center p.1 by unfold center; fun_prop).comp hx))

theorem scale_analytic : AnalyticAt ℝ scale 0 := by
  have hx : AnalyticAt ℝ (@Prod.fst ℝ ℝ) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hy : AnalyticAt ℝ (@Prod.snd ℝ ℝ) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hc : AnalyticAt ℝ (fun p : Plane => center p.1) 0 :=
    AnalyticAt.comp (g := center) (f := @Prod.fst ℝ ℝ) (by unfold center; fun_prop) hx
  exact hx.prod (hc.add ((hx.pow 2).mul hy))
theorem node_analytic : AnalyticAt ℝ node 0 := by unfold node center; fun_prop
theorem difference_analytic : AnalyticAt ℝ difference 0 :=
  solution_analytic.sub (polynomial_analytic _)

theorem scaled_bound :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 (0:Plane), |difference (scale p)| ≤ M*|p.1|^10 := by
  obtain ⟨M,d,_,hd,h⟩ := agreement
  refine ⟨M*14^10,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:Plane) (show 0 < min 1 (d/14) by positivity)]
    with p hp
  obtain ⟨hr,hd'⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hp)
  have hx : |p.1| ≤ 1 := (norm_fst_le p).trans hr
  have hy : |p.2| ≤ 1 := (norm_snd_le p).trans hr
  have hr' : |p.1| ≤ d/14 := (norm_fst_le p).trans hd'
  have h₁ : |(scale p).1| ≤ 14*|p.1| := by
    change |p.1| ≤ _
    linarith [abs_nonneg p.1]
  have h₂ : |(scale p).2| ≤ (14*|p.1|)^2 := by
    have he : |p.1^2*p.2| ≤ |p.1|^2 := by
      rw [abs_mul,abs_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hy
    apply (abs_add_le _ _).trans
    linarith only [center_bound (abs_nonneg _) hx (le_refl |p.1|),he,sq_nonneg |p.1|]
  have h₀ := h (14*|p.1|) (by positivity) (by linarith) _ h₁ h₂
  rw [mul_pow,← mul_assoc] at h₀
  exact h₀

theorem scaled :
    ∃ B : Plane → ℝ, AnalyticAt ℝ B 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), difference (scale p) = p.1^10*B p := by
  obtain ⟨M,h⟩ := scaled_bound
  have ha : AnalyticAt ℝ difference (scale 0) := by rw [scale_zero]; exact difference_analytic
  exact factor_bound (ha.comp scale_analytic) (h.mono fun _ hp _ => hp)

end Switching.Two.Affine.Graph
