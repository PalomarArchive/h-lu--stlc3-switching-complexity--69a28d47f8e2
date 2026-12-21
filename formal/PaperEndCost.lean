module
public import MCSSStatementBase

public import PaperEndPrice

@[expose] public section

/-! Uniform two-sided energy estimates for the endpoint cells,
including the first and last cell of each arc. -/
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
def levy (c ν β D : ℝ) := profilePrice β (D+2*c*(1-ν)) D

theorem levy_pos (hc : 0 < c) (hv : ν < 1) (hb : 0 < β) (hd : 0 < D) :
    0 < levy c ν β D := price_pos hb (by have := sub_pos.mpr hv; positivity) hd

def FitsLine (p : EndCell F X ψ g r τ h) (c ν D L δ : ℝ) :=
  ∀ t ∈ Icc 0 p.up.h, |(p.up.g t).2.1-model X c ν τ h t| ≤ D*δ*L*h

variable {p}
theorem FitsLine.err (hfit : p.FitsLine c ν D L δ) (T : Window X ψ g ν C L τ h)
    (hc : 0 < c) (hd : 0 < D) (he : δ ≤ 1) :
    p.up.On (fun q => |q.2.1| ≤ (D+2*c*(1-ν))*L*h) := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  intro t ht
  have ht' := ht
  rw [p.up_time] at ht'
  have h₀ := abs_sub_le (p.up.g t).2.1 (model X c ν τ h t) 0
  rw [sub_zero,sub_zero] at h₀
  linarith only [h₀,hfit t ht,model_bound T hc ht',
    mul_le_mul_of_nonneg_right he (show 0 ≤ D*L*h by positivity)]

theorem FitsLine.cost (hfit : p.FitsLine c ν D L δ) (T : Window X ψ g ν C L τ h)
    (hc : 0 < c) (hd : 0 < D) (hb : 0 < β) (he : 0 < δ) (he' : δ ≤ 1) :
    |β*p.word.energy-β*(2*c*(1-ν))^2/12*X (τ+h/2)^2*h^3| ≤ levy c ν β D*δ*L^2*h^3 := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  have hν := sub_pos.mpr T.run.active.2
  have hv : wt 1 = 1 := by norm_num [wt]
  have h₀ := profile_cost .ends p.up
    (show Continuous (model X c ν τ h) by unfold model Profile.linear; fun_prop)
    hb (show 0 < D+2*c*(1-ν) by positivity) hd hL hh (by rw [hv]; norm_num)
    (by rw [p.up_time,hv];linarith only [hh]) he he'
    (by simpa only [Kind.degree,pow_one] using! hfit.err T hc hd he')
    (by simpa only [Kind.degree,pow_one] using! hfit)
  rw [hv,one_mul,mul_one,p.up_time,model_cost] at h₀
  rw [Trip.energy,p.active]
  exact h₀

theorem FitsLine.score (hfit : p.FitsLine c ν D L δ) (T : Window X ψ g ν C L τ h)
    (hc : 0 < c) (hd : 0 < D) (hb : 0 < β)
    (hk : 4 ≤ k) (hg : Two.Grid .ends k P L (X (τ+h)-X τ))
    (hj : j < n) (he : 0 < ε) (hs : h ≤ δ*L) (ht : h ≤ δ)
    (ha : Allowance ε δ 1 (momentBound k 1) (levy c ν β D*spanFactor .ends ν P)
      (levy c ν β D*spanFactor .ends ν P)) :
    LocalScore .ends k β (β*(2*c*(1-ν))^2/12) L ε n j h (X (τ+h/2)) p.word := by
  have hh := T.run.length
  have hℓ := levy_pos hc T.run.active.2 hb hd
  have h₀ := hfit.cost T hc hd hb ha.pos ha.small
  refine local_score (i := .ends) (F := scalar F) (v := p.word) T.run hk hg hj he hs
    hℓ hℓ ha p.count p.balance ?_ (p.moment_bound T hk ha.pos hs ht) (fun _ => h₀) ?_
  · erw [p.duration,sub_self,abs_zero]
    have := ha.pos
    positivity
  apply h₀.trans
  rw [show Kind.ends.j = 3 from rfl]
  linarith only [mul_le_mul_of_nonneg_right ha.small
    (show 0 ≤ levy c ν β D*L^2*h^3 by positivity)]
end EndCell

end Switching.Two.Paper
