module
public import MCSSStatementBase

public import SharpProfiles

@[expose] public section

/-! Sharp lower bounds on one real leg. A derivative with fixed sign gives
the exact linear bound. A controlled perturbation of a linear derivative
gives the optimal quadratic bound, with a free constant term. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

open MeasureTheory Profile

namespace Leg
variable (v : Leg F u a b) {A₀ B M σ : ℝ}

theorem dual {p d W I : ℝ → ℝ}
    (dp : ∀ t, HasDerivAt p (d t) t)
    (dw : ∀ t, HasDerivAt W (p t) t)
    (di : ∀ t, HasDerivAt I ((p t)^2-2*W t*B) t)
    (hw : W 0 = 0) (hw' : W v.h = 0)
    (he : ∀ t ∈ Ioo 0 v.h,
      2*W t*((act F u (v.g t)).2.1-d t-B) ≤ σ*(v.g t).2.1^2+M) :
    I v.h-I 0 ≤ (1+σ)*v.integral errSq+v.h*M := by
  let f := fun t => 2*W t*((v.g t).2.1-p t)+I t
  let g := fun t => 2*p t*((v.g t).2.1-p t) +
    2*W t*((act F u (v.g t)).2.1-d t)+((p t)^2-2*W t*B)
  have hp := continuous_iff_continuousAt.mpr (fun t => (dp t).continuousAt)
  have hW := continuous_iff_continuousAt.mpr (fun t => (dw t).continuousAt)
  have hI := continuous_iff_continuousAt.mpr (fun t => (di t).continuousAt)
  have hc : ContinuousOn f (Icc 0 v.h) := by
    have := v.cont
    unfold f
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 v.h) : HasDerivAt f (g t) t :=
    ((((dw t).const_mul 2).mul ((v.dy t ht).sub (dp t))).add (di t))
  have hc' := (continuous_const (y := 1+σ) |>.mul cont_err |>.add
    (continuous_const (y := M))).comp_continuousOn v.cont
  have hh := integrate_above v.pos.le hc hd hc' (fun t ht => by
    change g t ≤ (1+σ)*(v.g t).2.1^2+M
    unfold g
    linarith only [he t ht,sq_nonneg ((v.g t).2.1-p t)])
  change f v.h-f 0 ≤ v.integral (fun q => (1+σ)*errSq q+M) at hh
  rw [v.integral_add (f := fun q => (1+σ)*errSq q) (continuous_const.mul cont_err)
      continuous_const,v.integral_mul,v.integral_const] at hh
  simpa [f,hw,hw'] using hh

theorem linear_cost (hs : |σ| = 1) (ha : 0 ≤ A₀)
    (he : ∀ t ∈ Ioo 0 v.h, A₀ ≤ σ*(act F u (v.g t)).2.1) :
    A₀^2*v.h^3/12 ≤ v.integral errSq := by
  have hi (t : ℝ) : HasDerivAt (lSquare (σ*A₀) v.h)
      (linear (σ*A₀) v.h t ^ 2-2*lWeight (σ*A₀) v.h t*0) t := by
    simpa only [mul_zero,sub_zero] using dls (σ*A₀) v.h t
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have hw (t : ℝ) (ht : t ∈ Ioo 0 v.h) :
      2*lWeight (σ*A₀) v.h t*((act F u (v.g t)).2.1-σ*A₀-0) ≤ 0*(v.g t).2.1^2+0 := by
    have h₁ : (t-v.h/2)^2/2-v.h^2/8 ≤ 0 := by linarith only [width (Ioo_subset_Icc_self ht)]
    have h₂ := mul_nonpos_of_nonpos_of_nonneg h₁
      (mul_nonneg ha (sub_nonneg.mpr (he t ht)))
    unfold lWeight
    rw [sub_zero,zero_mul,zero_add,show
      2*(σ*A₀*((t-v.h/2)^2/2-v.h^2/8))*((act F u (v.g t)).2.1-σ*A₀) =
      2*((t-v.h/2)^2/2-v.h^2/8)*(A₀*(σ*(act F u (v.g t)).2.1-σ^2*A₀)) by ring,hσ]
    linarith only [h₂]
  have h := v.dual (d := fun _ => σ*A₀) (B := 0) (σ := 0) (M := 0)
    (dl (σ*A₀) v.h) (dlw (σ*A₀) v.h) hi (by unfold lWeight; ring)
    (by unfold lWeight; ring) hw
  unfold lSquare at h
  simp only [mul_pow,hσ] at h
  linarith only [h]

theorem quadratic_cost (B : ℝ) (hδ : 0 ≤ δ) (hM : M*v.h ≤ δ)
    (he : ∀ t ∈ Ioo 0 v.h, |(act F u (v.g t)).2.1-linear A₀ v.h t-B| ≤
      δ*|A₀| *v.h+M*|(v.g t).2.1|) :
    (1-2160*δ)*(A₀^2*v.h^5/720) ≤ (1+δ)*v.integral errSq := by
  let I := fun t => qSquare A₀ v.h t-2*B*qAnti A₀ v.h t
  have hi (t : ℝ) : HasDerivAt I
      (quadratic A₀ v.h t ^ 2-2*qWeight A₀ v.h t*B) t := by
    convert (dqs A₀ v.h t).fun_sub ((dqa A₀ v.h t).const_mul (2*B)) using 1
    ring
  have hw (t : ℝ) (ht : t ∈ Ioo 0 v.h) :
      2*qWeight A₀ v.h t*((act F u (v.g t)).2.1-linear A₀ v.h t-B) ≤
        δ*(v.g t).2.1^2+3*δ*A₀^2*v.h^4 := by
    have hp := v.pos
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (qWeight_bound A₀ (Ioo_subset_Icc_self ht))
      (by norm_num : (0:ℝ) ≤ 2)) (he t ht) (abs_nonneg _) (by positivity)).trans
    have h₁ := mul_le_mul_of_nonneg_left hM
      (show 0 ≤ 2*|A₀| *v.h^2*|(v.g t).2.1| by positivity)
    have h₂ := mul_nonneg hδ (sq_nonneg (|A₀| *v.h^2-|(v.g t).2.1|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₂
    have h₃ := congrArg (fun x => 2*δ*x*v.h^4) (sq_abs A₀)
    linarith only [h₁,h₂,h₃]
  have h := v.dual (B := B) (σ := δ) (M := 3*δ*A₀^2*v.h^4)
    (dq A₀ v.h) (dqw A₀ v.h) hi (by unfold qWeight; ring) (by unfold qWeight; ring) hw
  unfold I qSquare qAnti at h
  linarith only [h]
end Leg

end Switching.Two
