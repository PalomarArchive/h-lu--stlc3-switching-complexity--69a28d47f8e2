module
public import MCSSStatementBase

public import GraphControl

@[expose] public section

/-! The transverse graph error is measured on weighted boxes, with
|r| ≤ R and |η| ≤ R². The minus residual there has order at least nine. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


theorem weighted_box (hr : 0 ≤ R) (hr' : R ≤ 1) (hs : |s| ≤ R) (he : |η| ≤ R^2) :
    ‖(s,η)‖ ≤ R := by
  refine norm_prod_le_iff.mpr ⟨hs,he.trans ?_⟩
  rw [sq]
  exact mul_le_of_le_one_right hr hr'

theorem shift_estimate (hk : 1 ≤ K) {δ : ℝ}
    (hh : ∀ p, ‖p‖ ≤ δ → Control K p)
    (hr : 0 ≤ R) (hd : R ≤ δ) (hs : |s| ≤ R) (he : |η| ≤ R) :
    |(trace (s,η)).2.1-η| ≤ K*R^2 := by
  have hp := zero_le_one.trans hk
  let u := fun z => (trace (z,η)).2.1-η
  have hu (z : ℝ) : HasDerivAt u (rate (z,η)).2.1 z :=
    (py.hasFDerivAt.comp_hasDerivAt z (trace_deriv z η)).sub_const η
  obtain ⟨z,hz,hz'⟩ := Paper.secant (X := u) (v := fun z => (rate (z,η)).2.1)
    (by simp [u]) hs (fun z _ => hu z)
  have hb : ‖(z,η)‖ ≤ R := norm_prod_le_iff.mpr ⟨hz.trans hs,he⟩
  have h := (hh _ (hb.trans hd)).shift.trans (mul_le_mul_of_nonneg_left hb hp)
  change |u s| ≤ _
  rw [hz',abs_mul,sq,← mul_assoc]
  exact mul_le_mul h hs (abs_nonneg _) (by positivity)

def bound (K : ℝ) := (K+1)^6+2*K^10

theorem residual_bound (hK : 1 ≤ K) (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hx : |x| ≤ K*R) (he : |e| ≤ K*R) (he' : |e| ≤ (K+1)*R^2)
    (ht : tail_size x e ≤ K) :
    |wm x e| ≤ bound K*R^9 := by
  have hk := zero_le_one.trans hK
  have h₁ : |wm x e-e^6| ≤ K*((K*R)^9+(K*R)^9) := by
    apply (tail_estimate x e).trans
    exact mul_le_mul ht (by gcongr) (by positivity) hk
  have h₂ : |e^6| ≤ (K+1)^6*R^9 := by
    rw [abs_pow]
    apply (pow_le_pow_left₀ (abs_nonneg _) he' 6).trans
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (by decide)) (by positivity)
  have h₃ := abs_sub_le (wm x e) (e^6) 0
  simp only [sub_zero] at h₃
  unfold bound
  linarith only [h₁,h₂,h₃]

theorem rate_bound (hk : 1 ≤ K) {δ : ℝ}
    (hh : ∀ p, ‖p‖ ≤ δ → Control K p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hd : R ≤ δ) (hs : |s| ≤ R) (he : |η| ≤ R^2) :
    |(rate (s,η)).2.2| ≤ bound K*R^9 + K*|gap s η| := by
  have hp := weighted_box hr hr' hs he
  have hc := hh _ (hp.trans hd)
  have hv := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hk)
  have he' : |(trace (s,η)).2.1| ≤ (K+1)*R^2 := by
    have h₁ := abs_sub_le (trace (s,η)).2.1 η 0
    simp only [sub_zero] at h₁
    linarith only [h₁,he,shift_estimate hk hh hr hd hs (he.trans (by rw [sq]; exact mul_le_of_le_one_right hr hr'))]
  have hu := residual_bound hk hr hr' (hc.x.trans hv) (hc.e.trans hv) he' hc.tail
  exact hc.normal.trans (add_le_add_left hu _)

end Switching.Two.Affine.Graph
