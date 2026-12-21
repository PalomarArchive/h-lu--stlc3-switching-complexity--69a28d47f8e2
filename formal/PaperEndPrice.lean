module
public import MCSSStatementBase

public import PaperEndCell

@[expose] public section

/-! The clock and both integrals of an endpoint triple are those of
its middle leg. The linear profile has the exact coefficient 1/12. -/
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

namespace EndCell
variable (p : EndCell F X ψ g r τ h)

def word : Trip (scalar F) End (X τ,0,0) (X (τ+h),0,0) :=
  .cons (Or.inl rfl) p.first (.cons (Or.inr rfl) p.up (.cons (Or.inl rfl) p.last (.nil _)))

theorem labels : p.word.labels = [-1,1,-1] := rfl

theorem count : p.word.pieces .ends = 1 := by simp [word,Trip.pieces,Trip.plus]

theorem active (f : State → ℝ) : p.word.active f = p.up.integral f := by
  norm_num [word,Trip.active,Trip.total,Leg.integral_mul,Leg.integral_const,wt]

theorem duration : p.word.clock = h := by
  rw [Trip.clock,p.active,Leg.integral_const,p.up_time,mul_one]

theorem balance : p.word.time = 2*p.word.clock-(X (τ+h)-X τ) := by
  rw [p.duration]
  simp only [word,Trip.time,p.first_time,p.up_time,p.last_time,retreat]
  ring

def model (X : ℝ → ℝ) (c ν τ h : ℝ) :=
  Profile.linear (-2*c*(1-ν)*X (τ+h/2)) h

theorem model_cost (X : ℝ → ℝ) (c ν τ h β : ℝ) :
    β*(∫ t in (0:ℝ)..h, (model X c ν τ h t)^2) =
      β*(2*c*(1-ν))^2/12*(X (τ+h/2))^2*h^3 := by
  rw [model,Profile.lCost]
  ring

theorem model_bound (T : Window X ψ g ν C L τ h) (hp : 0 < c)
    (ht : t ∈ Icc 0 h) : |model X c ν τ h t| ≤ 2*c*(1-ν)*L*h := by
  have hn := sub_pos.mpr T.run.active.2
  rw [model,Profile.linear,abs_mul,abs_mul,neg_mul,neg_mul,abs_neg,
    abs_of_pos (show 0 < 2*c*(1-ν) by positivity)]
  have hL := T.run.length.trans_le T.run.short
  exact mul_le_mul (mul_le_mul_of_nonneg_left T.run.bound (by positivity))
    ((Profile.center ht).trans (half_le_self T.run.length.le)) (abs_nonneg _) (by positivity)

include p

theorem profile (T : Window X ψ g ν C L τ h) (B₀ : RateBounds g κ B r)
    (hr : 2*L ≤ r) (hb : B*h ≤ 1/2) (hk : 0 < κ)
    (A₀ : CurveBounds g ψ c ν C R) (hr' : 2*L ≤ R) (hp : 0 < c)
    (ht : t ∈ Icc 0 h) :
    |(p.up.g t).2.1-model X c ν τ h t| ≤ Response.lineError c κ B C *(L^2*h+h^2) := by
  rw [p.transverse _ ht]
  exact p.response.profile T B₀ hr hb hk p.hit A₀ hr' hp ht

theorem approximation (T : Window X ψ g ν C L τ h) (B₀ : RateBounds g κ B r)
    (hr : 2*L ≤ r) (hb : B*h ≤ 1/2) (hk : 0 < κ)
    (A₀ : CurveBounds g ψ c ν C R) (hr' : 2*L ≤ R) (hp : 0 < c)
    (hL : L ≤ ε) (hh : h ≤ ε*L) (ht : t ∈ Icc 0 p.up.h) :
    |(p.up.g t).2.1-model X c ν τ h t| ≤ 2*Response.lineError c κ B C *ε*L*h := by
  rw [p.up_time] at ht
  have he := Response.lineError_pos hp hk (zero_lt_one.trans_le B₀.constant)
    (zero_lt_one.trans_le A₀.constant)
  have hs := T.run.length
  have hl := hs.trans_le T.run.short
  apply (p.profile T B₀ hr hb hk A₀ hr' hp ht).trans
  linarith only [mul_le_mul_of_nonneg_right hL
    (show 0 ≤ Response.lineError c κ B C*L*h by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ Response.lineError c κ B C*h by positivity)]

theorem moment_bound (T : Window X ψ g ν C L τ h) (hk : 4 ≤ k)
    (he : 0 < ε) (hh : h ≤ ε*L) (ht : h ≤ ε) :
    |p.word.amplitude k-(X (τ+h/2))^(2*k)*h| ≤ momentBound k 1*ε*L^(2*k)*h := by
  have h₀ := T.run.length
  have h₁ : p.up.On (fun q => |q.1-X (τ+h/2)| ≤ 2*h) := by
    intro t hv
    rw [p.up_time] at hv
    rw [p.line _ hv]
    exact T.sample p.response.input hv
  have h₂ : wt 1*p.up.h = h := by norm_num [wt,p.up_time]
  have h₃ := leg_moment_error p.up hk (h₀.trans_le T.run.short) right_pc T.run.bound
    he one_pos h₀ T.run.short hh ht h₁ (by rw [h₂]; linarith only [h₀])
    (by rw [h₂,sub_self,abs_zero]; positivity)
  rw [Trip.amplitude,p.active]
  simpa [wt] using h₃

end EndCell

end Switching.Two.Paper
