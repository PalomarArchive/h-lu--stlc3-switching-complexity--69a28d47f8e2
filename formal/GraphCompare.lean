module
public import MCSSStatementBase

public import GraphSolution

@[expose] public section

/-! Weighted agreement in the graph coordinates of the appendix. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def center (x : ℝ) := 3/2*x^2+9/4*x^3-683/4*x^4
def polynomial (p : Plane) := P p.1 (p.2-center p.1)

theorem center_id (x : ℝ) : center x = x^2/2+S x := by unfold center S; ring
@[simp] theorem center_zero : center 0 = 0 := by simp [center]
theorem center_bound (hr : 0 ≤ R) (hr' : R ≤ 1) (hx : |x| ≤ R) :
    |center x| ≤ 175*R^2 := by
  have h₂ : |x^2| ≤ R^2 := by rw [abs_pow]; gcongr
  have h₃ : |x^3| ≤ R^2 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_of_le_one hr hr' (by decide))
  have h₄ : |x^4| ≤ R^2 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_of_le_one hr hr' (by decide))
  unfold center
  rw [abs_le] at h₂ h₃ h₄ ⊢
  constructor <;> linarith [sq_nonneg R]

theorem inv_linear :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in 𝓝 (0:Plane), ‖xy_tangent.inv p‖ ≤ C*‖p‖ := by
  obtain ⟨C,U,hU,hC⟩ := (xy_tangent.inverse_analytic.contDiffAt (n := 1)).exists_lipschitzOnWith
  refine ⟨C+1,by simp,?_⟩
  filter_upwards [hU] with p hp
  have h : ‖xy_tangent.inv p‖ ≤ (C:ℝ)*‖p‖ := by
    simpa using hC.norm_sub_le hp (mem_of_mem_nhds hU)
  exact h.trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

theorem trace_point {p u : Plane} (hu : state u = point p (solution p)) :
    (trace u).2.1 = p.2-center p.1 ∧
    gap u.1 u.2 = solution p-polynomial p := by
  change ((coord.out (state u)).2.1 = _ ∧ (coord.out (state u)).2.2 = _)
  rw [hu]
  have he : p.2-p.1^2/2-S p.1 = p.2-center p.1 := by rw [center_id]; ring
  exact ⟨he,congrArg (fun e => solution p-P p.1 e) he⟩

theorem eta_bound {p u : Plane} {C δ : ℝ} (hk : 1 ≤ K) (hc : 1 ≤ C)
    (hh : ∀ p, ‖p‖ ≤ δ → Control K p) (hr : 0 ≤ R) (hr' : R ≤ 1) (hd : C*R ≤ δ)
    (hx : |p.1| ≤ R) (hy : |p.2| ≤ R^2) (hu : state u = point p (solution p))
    (hb : ‖u‖ ≤ C*R) :
    |u.2| ≤ (176+K*C^2)*R^2 := by
  have h := norm_prod_le_iff.mp hb
  have hr₁ := zero_le_one.trans hc
  have hs := shift_estimate (s := u.1) (η := u.2) hk hh (mul_nonneg hr₁ hr) hd h.1 h.2
  change |(trace u).2.1-u.2| ≤ K*(C*R)^2 at hs
  rw [(trace_point hu).1] at hs
  have hb' := center_bound hr hr' hx
  rw [abs_le] at hy hs hb' ⊢
  constructor <;> linarith only [hy,hs,hb']


theorem agreement :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ R, 0 ≤ R → R ≤ δ →
      ∀ p : Plane, |p.1| ≤ R → |p.2| ≤ R^2 →
        |solution p-polynomial p| ≤ M*R^10 := by
  obtain ⟨K,a,hk,ha,hh⟩ := uniform_control
  obtain ⟨C,hc,hl⟩ := inv_linear
  obtain ⟨b,hb,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hl.and solution_right)
  obtain ⟨M,d,hm,hd,h⟩ := weighted
  have hK := zero_lt_one.trans_le hk
  have hC := zero_lt_one.trans_le hc
  let B := C+(176+K*C^2)
  have hB : 0 < B := by unfold B; positivity
  have h₀ : C ≤ B := le_add_of_nonneg_right (by positivity)
  have h₁ : 176+K*C^2 ≤ B^2 := by
    apply le_trans (show 176+K*C^2 ≤ B from le_add_of_nonneg_left hC.le)
    nlinarith [hc.trans h₀]
  refine ⟨M*B^10,min (min 1 b) (min (a/C) (d/B)),by positivity,by positivity,?_⟩
  intro R hr hR p hx hy
  obtain ⟨⟨hr',hb'⟩,ha',hd'⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hR)
  have hcr : C*R ≤ a := (mul_comm _ _).trans_le ((le_div_iff₀ hC).mp ha')
  have hbr : B*R ≤ d := (mul_comm _ _).trans_le ((le_div_iff₀ hB).mp hd')
  have hp : ‖p‖ ≤ R := weighted_box hr hr' hx hy
  obtain ⟨h₂,h₃⟩ := hu (mem_closedBall_zero_iff.mpr (hp.trans hb'))
  let u := xy_tangent.inv p
  have hu' : ‖u‖ ≤ C*R := h₂.trans (mul_le_mul_of_nonneg_left hp hC.le)
  have h₄ := eta_bound hk hc hh hr hr' hcr hx hy h₃.symm hu'
  have hx' : |u.1| ≤ B*R :=
    (norm_prod_le_iff.mp hu').1.trans (mul_le_mul_of_nonneg_right h₀ hr)
  have hy' : |u.2| ≤ (B*R)^2 := by
    rw [mul_pow]
    exact h₄.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  rw [← (trace_point h₃.symm).2]
  simpa only [mul_pow,mul_assoc] using h _ (mul_nonneg hB.le hr) hbr _ _ hx' hy'

end Switching.Two.Affine.Graph
