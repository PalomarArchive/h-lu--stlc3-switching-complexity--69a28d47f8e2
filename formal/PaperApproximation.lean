module
public import MCSSStatementBase

public import PaperPCModel

@[expose] public section

/-! Two-sided integration errors for one leg. -/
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


theorem leg_energy_error (p : Leg F u a₀ b₀) (hf : Continuous f)
    (hh : p.On (fun q => |q.2.1| ≤ R))
    (he : ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-f t| ≤ ε) :
    |p.integral errSq-(∫ t in (0:ℝ)..p.h, (f t)^2)| ≤ p.h*((2*R+ε)*ε) := by
  have hc : Continuous (fun t => f t^2) := hf.pow 2
  have hb : ∀ t ∈ uIoc (0:ℝ) p.h, ‖errSq (p.g t)-f t^2‖ ≤ (2*R+ε)*ε := by
    rw [uIoc_of_le p.pos.le]
    intro t ht
    have h₀ := Ioc_subset_Icc_self ht
    have h₁ := hh _ h₀
    have h₂ := he t h₀
    have h₃ : |f t| ≤ R+ε := by
      have h₄ := abs_sub_le (f t) (p.g t).2.1 0
      rw [abs_sub_comm (f t) (p.g t).2.1,sub_zero,sub_zero] at h₄
      linarith only [h₄,h₁,h₂]
    rw [Real.norm_eq_abs,errSq,sq_sub_sq,abs_mul]
    apply mul_le_mul ((abs_add_le _ _).trans (by linarith only [h₁,h₃])) h₂ (abs_nonneg _)
    linarith only [(abs_nonneg _).trans h₁,(abs_nonneg _).trans h₂]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub (p.integrable cont_err) (hc.intervalIntegrable _ _),
    Real.norm_eq_abs,sub_zero,abs_of_pos p.pos,mul_comm _ p.h] at h
  exact h

theorem powers_error (n : ℕ) (hn : 1 ≤ n) (hR : 0 < R) (hd : 0 ≤ δ)
    (hx : |x| ≤ C*R) (hy : |y| ≤ C*R) (he : |x-y| ≤ δ*R) :
    |x^n-y^n| ≤ (n:ℝ)*C^(n-1)*δ*R^n := by
  have h₃ := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) (max_le hx hy) (n-1)
  apply (abs_pow_sub_pow_le x y n).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) h₃
    (pow_nonneg (le_max_of_le_left (abs_nonneg x)) _) (by positivity)).trans_eq ?_
  have he' : R^(n-1)*R = R^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [mul_pow]
  linear_combination (n:ℝ)*C^(n-1)*δ*he'

def momentBound (k : ℕ) (C : ℝ) := 8*(2*k:ℕ)*(3:ℝ)^(2*k-1)*2+C

theorem leg_moment_error (p : Leg F u a₀ b₀) (hk : 4 ≤ k) (hL : 0 < L)
    (hu : PC u) (hr : |z| ≤ L) (he : 0 < ε) (hc : 0 < C)
    (hh : 0 < h) (hl : h ≤ L) (hd : h ≤ ε*L) (ht : h ≤ ε)
    (hs : p.On (fun q => |q.1-z| ≤ 2*h)) (hdur : wt u*p.h ≤ 8*h)
    (htime : |wt u*p.h-h| ≤ C*h^2) :
    |wt u*p.integral (highMoment k)-z^(2*k)*h| ≤ momentBound k C*ε*L^(2*k)*h := by
  let W := (2*k:ℕ)*(3:ℝ)^(2*k-1)*(2*ε)*L^(2*k)
  have h₀ : p.On (fun q => |highMoment k q-z^(2*k)| ≤ W) := by
    intro t ht
    rw [highMoment,power_even]
    apply powers_error _ (by omega) hL (by positivity) _ _ _
    · have hx := abs_sub_le (p.g t).1 z 0
      rw [sub_zero,sub_zero] at hx
      linarith only [hx,hr,hl,hs t ht]
    · linarith
    linarith only [hs t ht,hd]
  have h₁ := p.integral_ge (cont_high k) (r := z^(2*k)-W) (fun t ht => by
    linarith only [(abs_le.mp (h₀ _ ht)).1])
  have h₂ := p.integral_le (cont_high k) (r := z^(2*k)+W) (fun t ht => by
    linarith only [(abs_le.mp (h₀ _ ht)).2])
  have h₃ : |p.integral (highMoment k)-p.h*z^(2*k)| ≤ p.h*W := by
    rw [abs_le]; constructor <;> linarith only [h₁,h₂]
  have h₄ : |wt u*p.integral (highMoment k)-wt u*p.h*z^(2*k)| ≤ 8*h*W := by
    rw [mul_assoc (wt u) p.h,← mul_sub,abs_mul,abs_of_nonneg (wt_mem hu).1]
    exact (mul_le_mul_of_nonneg_left h₃ (wt_mem hu).1).trans
      (by rw [← mul_assoc]; gcongr)
  have h₅ : |wt u*p.h*z^(2*k)-z^(2*k)*h| ≤ C*ε*h*L^(2*k) := by
    rw [mul_comm (z^(2*k)),← sub_mul,abs_mul,abs_pow]
    have ht' : C*h^2 ≤ C*ε*h := by
      nlinarith only [mul_le_mul_of_nonneg_right ht (mul_pos hc hh).le]
    exact mul_le_mul (htime.trans ht') (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity) (by positivity)
  apply (abs_sub_le _ _ _).trans ((add_le_add h₄ h₅).trans_eq ?_)
  unfold momentBound W
  ring

end Switching.Two.Paper
