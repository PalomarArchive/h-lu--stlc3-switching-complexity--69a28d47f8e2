module
public import MCSSStatementBase

public import PaperRate

@[expose] public section

/-! The interior endpoint data approximate the two boundary values of
the optimum quadratic in the actual active length. -/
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


def edgeError (κ B : ℝ) := |κ| *(4+timeError B)
def rateError (κ : ℝ) := 9+8*|κ|
def profileError (κ B : ℝ) := 2*edgeError κ B+16*rateError κ

theorem edgeError_nonneg (κ : ℝ) (hb : 0 < B) : 0 ≤ edgeError κ B := by
  have := timeError_pos hb
  unfold edgeError; positivity
theorem rateError_pos (κ : ℝ) : 0 < rateError κ := by unfold rateError; positivity
theorem profileError_pos (κ : ℝ) (hb : 0 < B) : 0 < profileError κ B := by
  have := edgeError_nonneg κ hb
  have := rateError_pos κ
  unfold profileError
  positivity

theorem Run.tiny (i : Kind) (hk : 4 ≤ k) (P : ℝ) (hv : 0 < ν) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {h x y z}, Run ν L h x y z → Two.Grid i k P L (y-x) → h ≤ ε*L := by
  filter_upwards [Two.Grid.tiny i hk P (show 0 < ν/2*ε by positivity)] with L ht h x y z S hg
  apply le_of_mul_le_mul_left _ (half_pos hv)
  exact S.rise.trans ((ht hg).trans_eq (mul_assoc _ _ _))

namespace Straight
variable (S : Straight J P B L x y e₀ e₁)
include S

theorem length_bound (hr : Run ν L h x y z) : S.leg.h ≤ 8*h :=
  S.time.le.trans ((S.speed.time hr.step).2.trans
    (mul_le_mul_of_nonneg_left hr.front.le (by norm_num)))

theorem square_bound (hL : L ≤ J.r) (hr : Run ν L h x y z) (hm : Mean J x y h)
    (hb : 0 < B) :
    |live S.u (y-x)^2-h^2| ≤ 9*timeError B*h^3 := by
  have ht := S.speed.live_pos hr.step
  have hh := hr.length
  have h₀ : live S.u (y-x)+h ≤ 9*h := by linarith [S.speed.alive hr.step,hr.front]
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos ht hh)]
  exact (mul_le_mul h₀ (S.elapsed hL hr hm hb) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem boundary {I : Prop} (hI : I)
    (hp : Prescribed ν κ L h x y z e₀ e₁ δ I)
    (hL : L ≤ J.r) (hl : L ≤ 1) (hr : Run ν L h x y z) (hm : Mean J x y h)
    (hb : 0 < B) (hh : h ≤ ε*L) (hd : δ ≤ ε) (he : 0 < ε) :
    |e₀-κ*(wt S.u)^2*z*S.leg.h^2/12| ≤ edgeError κ B*ε*L*h^2 ∧
    |e₁-e₀| ≤ edgeError κ B*ε*L*h^2 := by
  have h₁ := hr.length
  have h₂ := h₁.trans_le hr.short
  have h₃ := timeError_pos hb
  have h₄ : |κ| *(h+δ*L)*h^2 ≤ 2*|κ| *ε*L*h^2 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hh (mul_le_mul_of_nonneg_right hd h₂.le)) (abs_nonneg κ)) (sq_nonneg _)).trans_eq
    ring
  have h₅ : |bias κ z (live S.u (y-x))-bias κ z h| ≤
      |κ| *timeError B*ε*L*h^2 := by
    rw [bias,bias,← mul_sub,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)]
    apply (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.bound
      (abs_nonneg κ)) (by norm_num : (0:ℝ) ≤ 12)) (S.square_bound hL hr hm hb)
        (abs_nonneg _) (by positivity)).trans
    have h₀ := hh.trans (mul_le_of_le_one_right he.le hl)
    linarith only [mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ |κ| *timeError B*L*h^2 by positivity),
      show 0 ≤ |κ| *timeError B*ε*L*h^2 by positivity]
  have ha := (hp.start hI).trans h₄
  have ha' := (hp.finish hI).trans h₄
  have hc : κ*(wt S.u)^2*z*S.leg.h^2/12 = bias κ z (live S.u (y-x)) := by
    rw [S.time,live,bias]; ring
  unfold edgeError
  rw [hc]
  have h₆ : 0 ≤ |κ| *timeError B*ε*L*h^2 := by positivity
  constructor
  · apply (abs_sub_le _ (bias κ z h) _).trans
    rw [abs_sub_comm (bias κ z h)]
    linarith only [ha,h₅,show 0 ≤ |κ| *ε*L*h^2 by positivity]
  apply (abs_sub_le _ (bias κ z h) _).trans
  rw [abs_sub_comm _ e₀]
  linarith only [ha,ha',h₆]
end Straight

end Switching.Two.Paper
