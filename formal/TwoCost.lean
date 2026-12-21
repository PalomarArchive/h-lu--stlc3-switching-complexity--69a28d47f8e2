module
public import MCSSStatementBase

public import TwoEnvelope

@[expose] public section

/-! A cost test on an arbitrary subinterval. We differentiate a polynomial
multiplier times the transverse error, so we need neither a smooth control
nor integration by parts across switches. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

namespace Cost

def bell (l h t : ℝ) := (t-l)*(h-(t-l))
def prim (l h t : ℝ) := h*(t-l)^2/2-(t-l)^3/3
theorem bell_bounds {l h t : ℝ} (ht : t ∈ Ioo l (l+h)) :
    0 ≤ bell l h t ∧ bell l h t ≤ h*h ∧ |h-2*(t-l)| ≤ h := by
  obtain ⟨h1,h2⟩ := ht
  have h3 : 0 ≤ t-l := by linarith
  have h4 : 0 ≤ h-(t-l) := by linarith
  exact ⟨mul_nonneg h3 h4,mul_le_mul (by linarith) (by linarith) h4 (by linarith),
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem bell_deriv (l h t : ℝ) : HasDerivAt (bell l h) (h-2*(t-l)) t := by
  have d := (hasDerivAt_id' t).sub_const l
  convert d.mul (d.const_sub h) using 1
  · rfl
  ring

theorem prim_deriv (l h t : ℝ) : HasDerivAt (prim l h) (bell l h t) t := by
  have d := (hasDerivAt_id' t).sub_const l
  convert (((d.fun_pow 2).const_mul h).div_const 2).sub ((d.fun_pow 3).div_const 3) using 1
  · rfl
  unfold bell
  ring

theorem pointwise {l h t A M D σ E E' Z' : ℝ} (ht : t ∈ Ioo l (l+h))
    (hM : 0 ≤ M) (hh : 0 < h) (hs : M*h ≤ 1) (hh' : h ≤ 1)
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hd : 0 ≤ D) (hσ : |σ| = 1)
    (he : A-M*|E|-D ≤ σ*E') (hz : E^2/16-2*D ≤ Z') :
    -3*D - A^2*h^2/50000 ≤
      Z' + (A/1000*σ)*((h-2*(t-l))*E + bell l h t*E') - A^2/1000*bell l h t := by
  obtain ⟨hb,hb',hx⟩ := bell_bounds ht
  have hu : M*bell l h t ≤ h := by
    linarith only [mul_le_mul_of_nonneg_left hb' hM,mul_le_mul_of_nonneg_right hs hh.le]
  have hv : bell l h t ≤ 1 := hb'.trans (by nlinarith)
  have hbD : A*bell l h t*D ≤ D := by
    exact mul_le_of_le_one_left hd ((mul_le_of_le_one_left hb ha').trans hv)
  have hφ := mul_le_mul_of_nonneg_left he (mul_nonneg ha hb)
  have hx' : -(h*|E|) ≤ σ*((h-2*(t-l))*E) := by
    apply (abs_le.mp _).1
    rw [abs_mul,hσ,one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hv' := sq_nonneg (|E|/4-4*A*h/1000)
  have hAbs := sq_abs E
  linarith only [hv',hAbs,sq_nonneg (A*h),hz,hφ,hbD,hd,
    mul_le_mul_of_nonneg_left hx' ha,
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha (abs_nonneg E))]

theorem window {s : Leg F u a b} {l h A M D σ : ℝ}
    (hl : 0 ≤ l) (hr : l+h ≤ s.h) (hh : 0 < h) (hh' : h ≤ 1)
    (hM : 0 ≤ M) (hs : M*h ≤ 1) (ha : 0 ≤ A) (ha' : A ≤ 1)
    (hd : 0 ≤ D) (hσ : |σ| = 1)
    (he : ∀ t ∈ Ioo l (l+h),
      A-M*|(s.g t).2.1|-D ≤ σ*(act F u (s.g t)).2.1)
    (hz : s.On (fun q => q.2.1^2/16-2*D ≤ (act F u q).2.2)) :
    A^2*h^3/10000 ≤ b.2.2-a.2.2 + 3*D*s.h := by
  let f := fun t => (s.g t).2.2 + (A/1000*σ)*(bell l h t*(s.g t).2.1) -
    A^2/1000*prim l h t
  let d := fun t => (act F u (s.g t)).2.2 + (A/1000*σ)*((h-2*(t-l))*(s.g t).2.1 +
    bell l h t*(act F u (s.g t)).2.1) - A^2/1000*bell l h t
  have ho : Ioo l (l+h) ⊆ Ioo 0 s.h := Ioo_subset_Ioo hl hr
  have hc := s.cont.mono (Icc_subset_Icc hl hr)
  have cf : ContinuousOn f (Icc l (l+h)) := by
    unfold f bell prim
    fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo l (l+h)) : HasDerivAt f (d t) t :=
    ((s.dz _ (ho ht)).add (((bell_deriv l h t).mul (s.dy _ (ho ht))).const_mul
      (A/1000*σ))).sub ((prim_deriv l h t).const_mul (A^2/1000))
  have H := mvtLower (show l ≤ l+h by linarith) cf df (fun t ht =>
    pointwise ht hM hh hs hh' ha ha' hd hσ (he t ht) (hz _ (Ioo_subset_Icc_self (ho ht))))
  have hw : s.On (fun q => -3*D ≤ (act F u q).2.2) :=
    fun t ht => by linarith only [hz t ht,hd,sq_nonneg (s.g t).2.1]
  have H1 := Leg.lower hw le_rfl hl (by linarith)
  have H2 := Leg.lower hw (by linarith : 0 ≤ l+h) hr le_rfl
  rw [s.start] at H1
  rw [s.finish] at H2
  simp only [f,bell,prim,add_sub_cancel_left,sub_self] at H
  linarith only [H,H1,H2,mul_nonneg (sq_nonneg A) (pow_nonneg hh.le 3)]
end Cost

end Switching.Two
