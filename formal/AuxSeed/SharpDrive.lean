module

public import AuxSeed.SharpSlow
public import AuxSeed.SharpSlice

@[expose] public section

/-! Uniform small-scale linearization of the horizontal drive. The deviation
from a constant control is measured in the flow clock. The quadratic
coefficient includes p² because the profile is specified in active time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def Shape.forcing (J : Shape F k) (u x : ℝ) := x*J.B x*(J.v x-u)

namespace Jet
variable (A : Jet J)

theorem rate_bounded (H : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ x u : ℝ, |x| ≤ H*L → |u-J.v 0| ≤ H*L →
    |J.B x*A.dv*u-A.k₂*(wt u)^2| ≤ ε := by
  let f := fun p : Plane => J.B p.1*A.dv*(p.2+J.v 0)-A.k₂*(wt (p.2+J.v 0))^2
  have h : ContinuousAt f 0 := by
    have hb : ContinuousAt (fun p : Plane => J.B p.1) 0 :=
      A.smoothB.continuousAt.comp (f := fun p : Plane => p.1) (x := (0 : Plane)) continuousAt_fst
    unfold f wt
    fun_prop
  have h0 : f 0 = 0 := by
    have hp := J.ppos
    simp only [f,Prod.fst_zero,Prod.snd_zero,zero_add,k₂]
    change J.B 0*A.dv*J.v 0-J.B 0*A.dv*J.v 0/J.p₀^2*J.p₀^2 = 0
    rw [div_mul_cancel₀ _ (by positivity),sub_self]
  filter_upwards [near_square (near_abs h h0 he) H] with L hl x u hx hu
  simpa only [f,sub_add_cancel] using hl x (u-J.v 0) hx hu

theorem v_linear (H : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ x y : ℝ, |x| ≤ H*L → |y| ≤ H*L →
      |J.v x-J.v y-(x-y)*A.dv| ≤ ε*|x-y| := by
  have ha := (A.smoothv.hasStrictDerivAt A.deriv one_ne_zero).hasStrictFDerivAt
  have h := (hasStrictFDerivAt_iff_isLittleO.mp ha).def he
  filter_upwards [near_square h H] with L hl x y hx hy
  have h₁ := hl x y hx hy
  change ‖J.v x-J.v y-(x-y) • A.dv‖ ≤ ε*‖x-y‖ at h₁
  simpa only [Real.norm_eq_abs,smul_eq_mul] using h₁

include A in
theorem product_lip (H : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in 𝓝[>] 0, ∀ x y : ℝ, |x| ≤ H*L → |y| ≤ H*L →
      |x*J.B x-y*J.B y| ≤ M*|x-y| := by
  have ha : ContDiffAt ℝ 1 (fun x => x*J.B x) 0 := contDiffAt_id.mul A.smoothB
  obtain ⟨M,S,hS,h⟩ := ha.exists_lipschitzOnWith
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [near_box (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ S from hS) H] with L hl x y hx hy
  have h₁ := h.norm_sub_le (hl x hx) (hl y hy)
  simp only [Real.norm_eq_abs] at h₁
  linarith only [h₁,abs_nonneg (x-y)]

theorem drive_linear (hH : 0 < H) (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ x y u t : ℝ, PC u →
      |x| ≤ H*L → |y| ≤ H*L → |J.v y-u| ≤ ζ*L → |t| ≤ ζ*L → x-y = u*t →
      |J.forcing u x-J.forcing u y-A.k₂*(wt u)^2*y*t| ≤ ε*L*|t| := by
  obtain ⟨M,hM,hm⟩ := A.product_lip H
  let ζ := ε/(33*M)
  have hz : 0 < ζ := by unfold ζ; positivity
  have heq : 33*M*ζ = ε := mul_div_cancel₀ _ (by positivity)
  let η := ε/(12*H)
  have hη : 0 < η := by unfold η; positivity
  have heq' : 12*H*η = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨ζ,hz,?_⟩
  filter_upwards [small_pos,small_mul H J.pos,hm,A.v_linear H hη,
    A.rate_bounded (ζ+10*H) hη] with L hL hl h₁ h₂ h₃ x y u t hu hx hy hv ht he'
  have hx' := hx.trans hl.le
  have hy' := hy.trans hl.le
  have h₄ : |x-y| ≤ |t| := by
    rw [he',abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)
  have h₅ : |u-J.v 0| ≤ (ζ+10*H)*L := by
    apply (abs_sub_le _ (J.v y) _).trans
    rw [abs_sub_comm u]
    have h := (J.slope y 0 hy' (by simpa using J.pos.le)).2
    rw [sub_zero] at h
    linarith only [h,hv,hy]
  have h₆ : |J.v x-u| ≤ 11*ζ*L := by
    apply (abs_sub_le _ (J.v y) _).trans
    linarith only [(J.slope x y hx' hy').2,h₄,hv,ht]
  have h₇ : |y*J.B y| ≤ H*L*3 := by
    have hy₁ := (J.localB y hy').2
    rw [abs_mul,abs_of_pos (by linarith [hy₁.1] : 0 < J.B y)]
    exact mul_le_mul hy hy₁.2 (by linarith [hy₁.1]) (by positivity)
  have h₈ := h₃ y u (hy.trans (by linarith only [mul_pos hz hL,mul_pos hH hL])) h₅
  have eq : J.forcing u x-J.forcing u y-A.k₂*(wt u)^2*y*t =
      (x*J.B x-y*J.B y)*(J.v x-u)+y*J.B y*(J.v x-J.v y-(x-y)*A.dv)+
      y*(J.B y*A.dv*u-A.k₂*(wt u)^2)*t := by
    unfold Shape.forcing
    rw [he']; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul (y*J.B y),abs_mul (y*(J.B y*A.dv*u-A.k₂*(wt u)^2)),abs_mul y (J.B y*A.dv*u-A.k₂*(wt u)^2)]
  have h₉ := mul_le_mul ((h₁ x y hx hy).trans (mul_le_mul_of_nonneg_left h₄ hM.le))
    h₆ (abs_nonneg _) (by positivity)
  have h₁₀ := mul_le_mul h₇ ((h₂ x y hx hy).trans (mul_le_mul_of_nonneg_left h₄ hη.le))
    (abs_nonneg _) (by positivity)
  have h₁₁ := mul_le_mul_of_nonneg_right (mul_le_mul hy h₈ (abs_nonneg _) (by positivity))
    (abs_nonneg t)
  linarith only [h₉,h₁₀,h₁₁,congrArg (fun z => z*L*|t|) heq,
    congrArg (fun z => z*L*|t|) heq',show 0 ≤ ε*L*|t| by positivity]
end Jet

end ProofSeedSwitching.Two
