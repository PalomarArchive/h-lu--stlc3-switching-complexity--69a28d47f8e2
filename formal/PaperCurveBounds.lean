module
public import MCSSStatementBase

public import PaperBlends

@[expose] public section

/-! Uniform local estimates for the endpoint trials. The scale of the
reference arc and the cell duration are kept independent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}

open Affine.Flow

theorem between {f v : ℝ → ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hd : ∀ t, |t| ≤ r → HasDerivAt f (v t) t) :
    ∃ t, |t| ≤ r ∧ t ∈ uIcc x y ∧ f x-f y = v t*(x-y) := by
  have h₀ : ∀ z ∈ uIcc x y, |z| ≤ r := by
    intro z hz
    exact abs_le.mpr ⟨(le_min (abs_le.mp hx).1 (abs_le.mp hy).1).trans hz.1,
      hz.2.trans (max_le (abs_le.mp hx).2 (abs_le.mp hy).2)⟩
  rcases lt_trichotomy x y with h|h|h
  · rw [uIcc_of_le h.le] at h₀ ⊢
    obtain ⟨z,hz,he⟩ := mvt h
      (fun t ht => (hd t (h₀ _ ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (h₀ _ (Ioo_subset_Icc_self ht)))
    exact ⟨z,h₀ _ (Ioo_subset_Icc_self hz),Ioo_subset_Icc_self hz,by linarith⟩
  · subst y
    exact ⟨x,hx,left_mem_uIcc,by simp⟩
  rw [uIcc_of_ge h.le] at h₀ ⊢
  obtain ⟨z,hz,he⟩ := mvt h
    (fun t ht => (hd t (h₀ _ ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (h₀ _ (Ioo_subset_Icc_self ht)))
  exact ⟨z,h₀ _ (Ioo_subset_Icc_self hz),Ioo_subset_Icc_self hz,he⟩

theorem in_between {t x y z : ℝ} (ht : t ∈ uIcc x y)
    (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) : |t-z| ≤ r := by
  rw [abs_le] at hx hy ⊢
  have h₁ : -r+z ≤ min x y := le_min (by linarith only [hx]) (by linarith only [hy])
  have h₂ : max x y ≤ r+z := max_le (by linarith only [hx]) (by linarith only [hy])
  constructor <;> linarith only [h₁.trans ht.1,ht.2.trans h₂]

structure CurveBounds (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (c ν C r : ℝ) : Prop where
  radius : 0 < r
  constant : 1 ≤ C
  diff : ∀ x, |x| ≤ r → DifferentiableAt ℝ ψ x
  flat : ∀ x, |x| ≤ r → |ψ x| ≤ |x|
  rate : ∀ x, |x| ≤ r → |velocity g ψ x-ν| ≤ C*|x|
  slope : ∀ x, |x| ≤ r → |deriv ψ x-2*c*x| ≤ C*x^2

theorem Data.curve_bounds (D₀ : Data g H ψ k c ν ν₁ β d) :
    ∃ C r, CurveBounds g ψ c ν C r := by
  obtain ⟨P,S,hS,hP⟩ := (D₀.active.1.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hd := Expansion.differentiate (n := 2) D₀.leading (by fun_prop)
  have hh : deriv (fun t : ℝ => c*t^2) = fun t => 2*c*t := by
    ext t
    have hz := ((hasDerivAt_id' t).pow 2 |>.const_mul c).deriv
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hz
    rw [hz]
    ring
  rw [hh] at hd
  obtain ⟨v,hv,he⟩ := hd
  have h₀ : |deriv ψ 0| < 1 := by simp [D₀.origin.2.1]
  have h₁ := D₀.curve.deriv.continuousAt.abs.eventually (gt_mem_nhds h₀)
  have h₂ := hv.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one |v 0|))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (D₀.curve.eventually_analyticAt.and ((eventually_mem_set.mpr hS).and (h₁.and (he.and h₂))))
  have H₀ (x : ℝ) (hx : |x| ≤ r) := hb (mem_closedBall_zero_iff.mpr (show ‖x‖ ≤ r from hx))
  have h₃ (x : ℝ) (hx : |x| ≤ r) := (H₀ x hx).1.differentiableAt
  let C := (P:ℝ)+(|v 0|+1)
  refine ⟨C,r,hr,by unfold C; linarith [abs_nonneg (v 0),P.coe_nonneg],h₃,?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,_,hx'⟩ := between hx (by simpa using hr.le : |(0:ℝ)| ≤ r)
      (fun z hz => (h₃ z hz).hasDerivAt)
    rw [D₀.origin.1,sub_zero,sub_zero] at hx'
    rw [hx',abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (H₀ t ht).2.2.1.le
  · intro x hx
    have ht := hP.norm_sub_le (H₀ x hx).2.1 (mem_of_mem_nhds hS)
    rw [D₀.active.2.1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  intro x hx
  have h₄ := (H₀ x hx).2.2.2
  rw [h₄.1,id_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg x),mul_comm]
  exact mul_le_mul_of_nonneg_right (h₄.2.le.trans (le_add_of_nonneg_left P.coe_nonneg))
    (sq_nonneg x)

end Switching.Two.Paper
