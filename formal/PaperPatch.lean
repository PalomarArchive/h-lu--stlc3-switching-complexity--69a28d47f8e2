module
public import MCSSStatementBase

public import PaperWeight

@[expose] public section

/-! A single neighbourhood for the local scalar equations. The bounds
are independent of the duration, number of legs and negative slopes. -/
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


structure Patch (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (K : ℝ) (p : Plane) : Prop where
  curve : AnalyticAt ℝ ψ p.1
  speed : AnalyticAt ℝ (velocity g ψ) p.1
  coeff : AnalyticAt ℝ (coefficient g ψ) p
  bound : |coefficient g ψ p| ≤ K
  eq : g p.1 (ψ p.1+p.2)-g p.1 (ψ p.1) = coefficient g ψ p*p.2
  match_speed : g p.1 (ψ p.1) = velocity g ψ p.1 * deriv ψ p.1

theorem Normal.patch (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ p : Plane, ‖p‖ ≤ r → Patch g ψ K p := by
  let K := |coefficient g ψ 0|+1
  have hk : |coefficient g ψ 0| < K := by unfold K; linarith
  have ha := coefficient_analytic N.horizontal D.curve D.origin.1
  have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  have hh : ∀ᶠ p in 𝓝 (0:Plane), Patch g ψ K p := by
    filter_upwards [ht.eventually D.curve.eventually_analyticAt,
      ht.eventually D.active.1.eventually_analyticAt,ha.eventually_analyticAt,
      ha.continuousAt.abs.eventually (gt_mem_nhds hk),transverse_eq N.horizontal D.curve D.origin.1,
      ht.eventually D.speed.equation] with p hp hs hc hb he hv
    exact ⟨hp,hs,hc,hb.le,he,hv⟩
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  exact ⟨K,r,(abs_nonneg _).trans_lt hk,hr,fun _ hp => hb (mem_closedBall_zero_iff.mpr hp)⟩

theorem Data.local_speeds (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ x in 𝓝 (0:ℝ), ν/2 < velocity g ψ x ∧ velocity g ψ x < 1 ∧
      |ν₁|/2 < |deriv (velocity g ψ) x| ∧
      c*|x| ≤ |deriv ψ x| ∧ |deriv ψ x| ≤ (3*c)*|x| := by
  have hv := D.active.1
  have hv₀ := D.active.2.1
  have hv₁ := D.active.2.2.deriv
  have h := D.curve.deriv.choose_spec.dslope_fslope.continuousAt
  have hh : dslope (deriv ψ) 0 0 = 2*c := by rw [dslope_same,D.origin.2.2]
  have hc := D.signs.1
  have hn := half_lt_self (abs_pos.mpr D.signs.2.2.1)
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds (show ν/2 < velocity g ψ 0 by
    rw [hv₀]; exact half_lt_self D.signs.2.1.1)),
    hv.continuousAt.eventually (gt_mem_nhds (show velocity g ψ 0 < 1 by
      rw [hv₀]; exact D.signs.2.1.2)),
    hv.deriv.continuousAt.abs.eventually (lt_mem_nhds
      (show |ν₁|/2 < |deriv (velocity g ψ) 0| by rwa [hv₁])),
    h.eventually (Ioo_mem_nhds (show c < dslope (deriv ψ) 0 0 by linarith)
      (show dslope (deriv ψ) 0 0 < 3*c by linarith))] with x h₁ h₂ h₃ h₄
  have he : x*dslope (deriv ψ) 0 x = deriv ψ x := by
    simpa [D.origin.2.1] using sub_smul_dslope (deriv ψ) 0 x
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [← he,abs_mul,abs_of_pos (hc.trans h₄.1),mul_comm |x|]
  exact ⟨mul_le_mul_of_nonneg_right h₄.1.le (abs_nonneg _),
    mul_le_mul_of_nonneg_right h₄.2.le (abs_nonneg _)⟩

theorem Normal.local_horizontal (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ p in 𝓝 (0:Plane), c*ν < deriv (fun x => g x p.2) p.1 ∧
      deriv (fun x => g x p.2) p.1 < 3*c*ν := by
  let A := Function.uncurry g
  have h₀ : dx A 0 = 2*c*ν :=
    (dx_deriv (r := 0) (η := 0) N.horizontal).deriv.symm.trans D.slope.2
  have hc : 0 < c*ν := mul_pos D.signs.1 D.signs.2.1.1
  have hh : dx A 0 ∈ Ioo (c*ν) (3*c*ν) := ⟨by linarith,by linarith⟩
  filter_upwards [N.horizontal.eventually_analyticAt,
    (analytic_dx N.horizontal).continuousAt.eventually_mem (Ioo_mem_nhds hh.1 hh.2)]
      with p hp hs
  have he : deriv (fun x => g x p.2) p.1 = dx A p := (dx_deriv (r := p.1) (η := p.2) hp).deriv
  rw [he]
  exact hs

end Switching.Two.Paper
