module
public import MCSSStatementBase

public import ProfileQuad

@[expose] public section

/-! The two inequalities on an arbitrary compact interval [a,b].
The real number σ selects either sign of the derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Profile
open Set Filter MeasureTheory
open scoped Topology
variable {f g d p : ℝ → ℝ} {a b h u σ : ℝ}


def SignedBelow (a b σ u : ℝ) (g : ℝ → ℝ) : Prop :=
  |σ| = 1 ∧ 0 ≤ u ∧ ∀ t ∈ Ioo a b, u ≤ σ*g t

theorem SignedBelow.residual (hs : SignedBelow a b σ u g) (t : ℝ) (ht : t ∈ Ioo 0 (b-a)) :
    0 ≤ σ*u*(g (a+t)-σ*u) := by
  have h := hs.2.2 (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs.1,one_pow]
  rw [show σ*u*(g (a+t)-σ*u) = u*(σ*g (a+t)-σ^2*u) by ring,hσ,one_mul]
  exact mul_nonneg hs.2.1 (sub_nonneg.mpr h)

theorem shift {m : ℝ}
    (he : Fit (b-a) (fun t => f (a+t)) p m) :
    m ≤ (∫ t in a..b, (f t)^2) ∧
      ((∫ t in a..b, (f t)^2) = m ↔ EqOn f (fun t => p (t-a)) (Icc a b)) := by
  obtain ⟨_,hm,he⟩ := he
  have hs : (∫ t in (0:ℝ)..(b-a), (f (a+t))^2) = (∫ t in a..b, (f t)^2) := by
    simpa only [add_zero,add_sub_cancel] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := b-a) (fun t => (f t)^2) a)
  rw [hs] at hm he
  refine ⟨hm,he.trans ⟨?_,?_⟩⟩
  · intro h x hx
    have h' := h (show x-a ∈ Icc 0 (b-a) from
      ⟨sub_nonneg.mpr hx.1,sub_le_sub_right hx.2 _⟩)
    simpa using h'
  intro h x hx
  have h' := h (show a+x ∈ Icc a b from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  simpa using h'

theorem shift_cont (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => f (a+t)) (Icc 0 (b-a)) := by
  apply hf.comp (f := fun t => a+t) (by fun_prop)
  intro t ht
  change a+t ∈ Icc a b
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem shift_deriv (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    ∀ t ∈ Ioo 0 (b-a), HasDerivAt (fun x => f (a+x)) (g (a+t)) t := by
  intro t ht
  have hh := hd (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [mul_one] using! hh.comp t ((hasDerivAt_id' t).const_add a)

theorem linear_bound (hh : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hs : SignedBelow a b σ u g) :
    u^2*(b-a)^3/12 ≤ (∫ t in a..b, (f t)^2) ∧
      ((∫ t in a..b, (f t)^2) = u^2*(b-a)^3/12 ↔
        EqOn f (fun t => σ*u*((t-a)-(b-a)/2)) (Icc a b)) := by
  have h := linear_fit (sub_pos.mpr hh) (shift_cont hf) (shift_deriv hd) hs.residual
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs.1,one_pow]
  rw [mul_pow,hσ,one_mul] at h
  exact shift h

theorem quadratic_bound (hh : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hd' : ∀ t ∈ Ioo a b, HasDerivAt g (d t) t) (hs : SignedBelow a b σ u d) :
    u^2*(b-a)^5/720 ≤ (∫ t in a..b, (f t)^2) ∧
      ((∫ t in a..b, (f t)^2) = u^2*(b-a)^5/720 ↔
        EqOn f (fun t => σ*u/2*(((t-a)-(b-a)/2)^2-(b-a)^2/12)) (Icc a b)) := by
  have h := quadratic_fit (sub_pos.mpr hh) (shift_cont hf) (shift_cont hg)
    (shift_deriv hd) (shift_deriv hd') hs.residual
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs.1,one_pow]
  rw [mul_pow,hσ,one_mul] at h
  have he : (fun t => σ*u/2*(((t-a)-(b-a)/2)^2-(b-a)^2/12)) =
      fun t => quadratic (σ*u) (b-a) (t-a) := by ext; unfold quadratic; ring
  rw [he]
  exact shift h

end Switching.Two.Profile
