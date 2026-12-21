module
public import MCSSStatementBase

public import PaperPrice

@[expose] public section

/-! Integral bounds for a single shot between the prescribed nodes of
the nonuniform mesh in Section 5. -/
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

namespace Straight

def fifthError (B : ℝ) := 5*(8:ℝ)^4*timeError B
def interiorPrice (A : Jet J) (B : ℝ) :=
  profilePrice A.β (errConst B) (profileError A.k₂ B)+A.K .interval*fifthError B

theorem interiorPrice_pos (A : Jet J) (hb : 0 < B) : 0 < interiorPrice A B := by
  have h₀ := timeError_pos hb
  have h₁ := A.Kpos .interval
  exact add_pos (price_pos A.βpos (errConst_pos hb) (profileError_pos _ hb))
    (mul_pos h₁ (by unfold fifthError; positivity))

variable (S : Straight J P B L x y e₀ e₁)
include S
theorem balance : S.word.time = 2*S.word.clock-(y-x) := by
  rw [S.physical,S.active,S.speed.live_eq]
  ring

theorem moment : S.word.amplitude k = wt S.u*S.leg.integral (highMoment k) := by
  rw [word,Leg.trip,Trip.amplitude,Trip.active_cons]
  change _+0 = _
  rw [add_zero]
  rfl

theorem total_live (hr : Run ν L h x y z) : wt S.u*S.leg.h ≤ 8*h := by
  rw [S.time]
  exact (S.speed.alive hr.step).trans (mul_le_mul_of_nonneg_left hr.front.le (by norm_num))

theorem fifth_bound (hL : L ≤ J.r) (hr : Run ν L h x y z) (hm : Mean J x y h)
    (hb : 0 < B) (hh : h ≤ ε) :
    |live S.u (y-x)^5-h^5| ≤ fifthError B*ε*h^5 := by
  have h₁ := hr.length
  have h₂ := timeError_pos hb
  have h₃ := h₁.trans_le hh
  have h₄ := S.total_live hr
  rw [S.time,← live] at h₄
  have h₅ : |live S.u (y-x)-h| ≤ timeError B*ε*h :=
    (S.elapsed hL hr hm hb).trans (by
      linarith only [mul_le_mul_of_nonneg_right hh (mul_pos h₂ h₁).le])
  have h₆ := powers_error 5 (by decide) h₁ (show 0 ≤ timeError B*ε by positivity)
    (C := 8) (by rwa [abs_of_pos (S.speed.live_pos hr.step)])
    (by rw [abs_of_pos h₁]; linarith) h₅
  unfold fifthError
  norm_num at h₆ ⊢
  linarith only [h₆]

theorem moment_bound (hL : L ≤ J.r) (hr : Run ν L h x y z) (hm : Mean J x y h)
    (hb : 0 < B) (he : 0 < ε) (hh : h ≤ ε) (ht : h ≤ ε*L) :
    |S.word.amplitude k-z^(2*k)*h| ≤ momentBound k (timeError B)*ε*L^(2*k)*h := by
  have h₀ := S.leg.rises (J := J.comparison) S.speed S.time (S.bounds.imp fun _ hq => hq.safe)
  rw [S.moment]
  apply leg_moment_error S.leg J.order (hr.length.trans_le hr.short) S.speed.pc hr.bound
    he (timeError_pos hb) hr.length hr.short ht hh _ (S.total_live hr)
  · rw [S.time]
    exact S.elapsed hL hr hm hb
  intro t hv
  have h₁ : (S.leg.g t).1 ∈ Icc x y := by simpa using h₀ t hv
  exact (hr.nearby h₁).trans (by linarith [hr.length])

theorem boundary_cost (A : Jet J) (hb : 0 < B) (hr : Run ν L h x y z) :
    |A.β*S.word.energy-A.K .interval*z^2*h^5| ≤
      edgePrice A.β (errConst B) (A.K .interval)*L^2*h^5 := by
  rw [S.energy]
  exact edge_cost .interval S.leg A.βpos (A.Kpos _) hr.length S.speed.wp.le
    (S.total_live hr) hr.bound (S.err hr hb)

theorem model_cost (hβ : 0 < β) (hK : 0 < K) (hd : 0 < D)
    (hf : Continuous f) (hvalue : β*wt S.u*(∫ t in (0:ℝ)..S.leg.h, (f t)^2) =
      K*z^2*(live S.u (y-x))^5) (hL : L ≤ J.r) (hr : Run ν L h x y z)
    (hm : Mean J x y h) (hb : 0 < B) (he : 0 < ε) (he' : ε ≤ 1) (hh : h ≤ ε)
    (hfit : ∀ t ∈ Icc 0 S.leg.h, |(S.leg.g t).2.1-f t| ≤
        D*ε*L*h^2) :
    |β*S.word.energy-K*z^2*h^5| ≤ (profilePrice β (errConst B) D+K*fifthError B)*ε*L^2*h^5 := by
  have h₀ := profile_cost .interval S.leg hf
    hβ (errConst_pos hb) hd (hr.length.trans_le hr.short)
    hr.length S.speed.wp.le (S.total_live hr) he he' (S.err hr hb) hfit
  rw [hvalue] at h₀
  have h₁ : |K*z^2*live S.u (y-x)^5-K*z^2*h^5| ≤
      K*L^2*(fifthError B*ε*h^5) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ K*z^2 by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hr.bound _) hK.le)
      (S.fifth_bound hL hr hm hb hh) (abs_nonneg _) (by positivity)
  rw [S.energy]
  apply (abs_sub_le _ _ _).trans ((add_le_add h₀ h₁).trans_eq ?_)
  change _ * ε * L^2*h^5 + _ = _
  ring

theorem interior_cost (A : Jet J) (hL : L ≤ J.r) (hr : Run ν L h x y z)
    (hm : Mean J x y h) (hb : 0 < B) (he : 0 < ε) (he' : ε ≤ 1) (hh : h ≤ ε)
    (hfit : ∀ t ∈ Icc 0 S.leg.h, |(S.leg.g t).2.1-S.model A.k₂ z t| ≤
        profileError A.k₂ B*ε*L*h^2) :
    |A.β*S.word.energy-A.K .interval*z^2*h^5| ≤ interiorPrice A B*ε*L^2*h^5 := by
  exact S.model_cost A.βpos (A.Kpos _) (profileError_pos _ hb)
    (show Continuous (S.model A.k₂ z) by unfold model Profile.quadratic; fun_prop)
    (S.cost A z) hL hr hm hb he he' hh hfit

end Straight

end Switching.Two.Paper
