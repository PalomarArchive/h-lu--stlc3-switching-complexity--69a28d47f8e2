module
public import MCSSStatementBase

public import PaperRolle
public import AttainQuadratic

@[expose] public section

/-! Quadratic error for the zero-displacement construction of Section 3.
Its integral price is six times the centered price in Section 5. -/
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

def pinned (D h t : ℝ) := D*t*(t-h)/2

theorem pinned_cost (D h : ℝ) :
    (∫ t in (0:ℝ)..h, (pinned D h t)^2) = D^2*h^5/120 := by
  let f := fun t : ℝ => D^2*(t^5/20-h*t^4/8+h^2*t^3/12)
  have hf (t : ℝ) : HasDerivAt f ((pinned D h t)^2) t := by
    have hd := hasDerivAt_id' t
    convert ((((hd.fun_pow 5).div_const 20).fun_sub
      (((hd.fun_pow 4).const_mul h).div_const 8)).fun_add
      (((hd.fun_pow 3).const_mul (h^2)).div_const 12)).const_mul (D^2) using 1
    unfold pinned
    ring
  have hc : Continuous (pinned D h) := by unfold pinned; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun t _ => hf t)
    ((hc.pow 2).intervalIntegrable _ _)]
  unfold f
  ring

theorem sixfold (D h : ℝ) :
    (∫ t in (0:ℝ)..h, (pinned D h t)^2) =
      6*(∫ t in (0:ℝ)..h, (Profile.quadratic D h t)^2) := by
  rw [pinned_cost,Profile.qCost]
  ring

namespace Straight
variable (S : Straight J P B L x y 0 0)

def pinnedModel (κ z : ℝ) := pinned (κ*(wt S.u)^2*z) S.leg.h

theorem pinned_active (κ z t : ℝ) :
    S.pinnedModel κ z t = pinned (κ*z) (live S.u (y-x)) (wt S.u*t) := by
  unfold pinnedModel pinned
  rw [S.time,live]
  ring

theorem pinned_price (A : Jet J) (z : ℝ) :
    A.β*wt S.u*(∫ t in (0:ℝ)..S.leg.h, (S.pinnedModel A.k₂ z t)^2) =
      (6*A.K .interval)*z^2*(live S.u (y-x))^5 := by
  rw [pinnedModel,sixfold,← mul_assoc,mul_right_comm _ 6]
  change (A.β*wt S.u*(∫ t in (0:ℝ)..S.leg.h, (S.model A.k₂ z t)^2))*6 = _
  rw [S.cost]
  ring

end Straight

theorem pinned_model (A : Jet J) (P : ℝ) (hb : 0 < B) (hv : 0 < ν) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {h x y z} (S : Straight J P B L x y 0 0),
      Run ν L h x y z → ∀ t ∈ Icc 0 S.leg.h,
        |(S.leg.g t).2.1-S.pinnedModel A.k₂ z t| ≤ profileError A.k₂ B*ε*L*h^2 := by
  filter_upwards [small_pos,Run.tiny .interval J.order P hv he,
    A.comparison.pc_derivative P hb he] with L hL ht hd h x y z S hs t h₀
  have hh := ht hs S.trial.grid
  have hu := rateError_pos A.k₂
  have h₁ := hs.length
  have h₂ := hd S.leg S.trial S.speed S.near S.time S.bounds
  have h₃ := S.leg.match_quadratic (z := 0) (ε := 0)
    (show 0 ≤ rateError A.k₂*ε*L*h by positivity)
    (fun t hv => S.adjust (κ := A.k₂) hs hh he hv (h₂ t hv))
    (by simp) (by simp) t h₀
  rw [zero_add] at h₃
  refine h₃.trans ?_
  have h₄ := mul_le_mul_of_nonneg_left (S.length_bound hs)
    (show 0 ≤ rateError A.k₂*ε*L*h by positivity)
  have h₅ : 0 ≤ edgeError A.k₂ B*ε*L*h^2 := by
    have := edgeError_nonneg A.k₂ hb
    positivity
  unfold profileError
  linarith only [h₄,h₅]

end Switching.Two.Paper
