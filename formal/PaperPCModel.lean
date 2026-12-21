module
public import MCSSStatementBase

public import PaperBoundary

@[expose] public section

/-! Uniform quadratic approximation on all the unexceptional cells,
with the midpoint of the reference arc as coefficient. -/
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
variable (S : Straight J P B L x y e₀ e₁)

def model (κ z : ℝ) :=
  Profile.quadratic (κ*(wt S.u)^2*z) S.leg.h

theorem model_active (κ z t : ℝ) :
    S.model κ z t = Profile.quadratic (κ*z) (live S.u (y-x)) (wt S.u*t) := by
  unfold model Profile.quadratic
  rw [S.time,live]
  ring

theorem cost (A : Jet J) (z : ℝ) :
    A.β*wt S.u*(∫ t in (0:ℝ)..S.leg.h, (S.model A.k₂ z t)^2) =
      A.K .interval*z^2*(live S.u (y-x))^5 := by
  rw [model,Profile.qCost,S.time,live,Jet.K]
  ring

def errConst (B : ℝ) := driftCap B (straightCap B)
theorem errConst_pos (hb : 0 < B) : 0 < errConst B := drift_pos hb (straight_pos hb)

include S
theorem err (hr : Run ν L h x y z) (hb : 0 < B) :
    S.leg.On (fun q => |q.2.1| ≤ errConst B*L*h^2) := by
  intro t ht
  have h₀ := errConst_pos hb
  have h₁ := hr.step
  have h₂ := hr.length.trans_le hr.short
  rw [mul_assoc]
  exact (S.bounds t ht).e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hr.segment.radius (pow_le_pow_left₀ h₁.le hr.front.le 2)
      (sq_nonneg _) h₂.le) h₀.le)

theorem adjust (hr : Run ν L h x y z) (hh : h ≤ ε*L) (he : 0 < ε)
    {t α : ℝ} (ht : t ∈ Icc 0 S.leg.h)
    (hg : |(act (shadow F) S.u (S.leg.g t)).2.1-α-κ*(wt S.u)^2*x*t| ≤
      9*ε*L*(y-x)) :
    |(act (shadow F) S.u (S.leg.g t)).2.1-α-κ*(wt S.u)^2*z*t| ≤ rateError κ*ε*L*h := by
  have h₀ := hr.length
  have h₁ := h₀.trans_le hr.short
  have hx := (hr.nearby (left_mem_Icc.mpr (sub_nonneg.mp hr.step.le))).trans hh
  have hw : (wt S.u)^2 ≤ 1 := pow_le_one₀ S.speed.wp.le (wt_mem S.speed.pc).2
  have ht' : |t| ≤ 8*h := by rw [abs_of_nonneg ht.1]; exact ht.2.trans (S.length_bound hr)
  have hm : |κ*(wt S.u)^2*(x-z)*t| ≤ |κ| *1*(ε*L)*(8*h) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (wt S.u))]
    gcongr
  rw [abs_le] at hg hm ⊢
  unfold rateError
  constructor <;> linarith only [hg,hm,mul_le_mul_of_nonneg_left hr.front.le
    (show 0 ≤ ε*L by positivity)]
end Straight

theorem straight_model (A : Jet J) (P : ℝ) (hb : 0 < B) (hv : 0 < ν) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {h x y z e₀ e₁ δ} (S : Straight J P B L x y e₀ e₁),
      Run ν L h x y z → Mean J x y h → δ ≤ ε →
      ∀ {I : Prop}, Prescribed ν A.k₂ L h x y z e₀ e₁ δ I → I →
      ∀ t ∈ Icc 0 S.leg.h, |(S.leg.g t).2.1-S.model A.k₂ z t| ≤
        profileError A.k₂ B*ε*L*h^2 := by
  filter_upwards [small_pos,small_lt one_pos,small_lt J.pos,
    Run.tiny .interval J.order P hv he,A.comparison.pc_derivative P hb he]
    with L hL hl hr ht hd h x y z e₀ e₁ δ S hs hm hδ I hp hI t h₀
  have hh := ht hs S.trial.grid
  obtain ⟨ha,hc⟩ := S.boundary hI hp hr.le hl.le hs hm hb hh hδ he
  have hu := rateError_pos A.k₂
  have h₁ := hs.length
  have h₂ := hd S.leg S.trial S.speed S.near S.time S.bounds
  have h₃ := S.leg.center_quadratic
    (show 0 ≤ rateError A.k₂*ε*L*h by positivity)
    (fun t hv => S.adjust (κ := A.k₂) hs hh he hv (h₂ t hv)) ha hc t h₀
  refine h₃.trans ?_
  unfold profileError
  linarith only [mul_le_mul_of_nonneg_left (S.length_bound hs)
    (show 0 ≤ rateError A.k₂*ε*L*h by positivity)]

end Switching.Two.Paper
