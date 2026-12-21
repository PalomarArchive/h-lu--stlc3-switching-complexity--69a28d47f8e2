module
public import MCSSStatementBase

public import PaperBracket

@[expose] public section

/-! Scalar shape of a successful endpoint cell. All constants are
independent of the cell and the choice of the shooting root. -/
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

namespace Response

def centeringError (κ B C : ℝ) := C+remainder κ B C/κ
def lineError (c κ B C : ℝ) := 2*B+4*C+4*c+2*c*centeringError κ B C

theorem centering_pos (hk : 0 < κ) (hb : 0 < B) (hc : 0 < C) :
    0 < centeringError κ B C := by unfold centeringError remainder; positivity
theorem lineError_pos (hp : 0 < c) (hk : 0 < κ) (hb : 0 < B) (hc : 0 < C) :
    0 < lineError c κ B C := by
  have := centering_pos hk hb hc
  unfold lineError
  positivity

variable (p : Response X ψ g Y r τ h α) (T : Window X ψ g ν C L τ h)
  (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
  (hk : 0 < κ) (hy : disparity X ψ Y τ h = 0)
  (A₀ : CurveBounds g ψ c ν C r₀) (hr' : 2*L ≤ r₀) (hp : 0 < c)
include p T B₀ hr hb hk hy

theorem offset_center (ht : t ∈ Icc 0 h) :
    |offset X τ α t-(1-ν)*(t-h/2)| ≤ centeringError κ B C *L*h := by
  rw [abs_le]
  unfold centeringError
  constructor <;> linarith only [abs_le.mp (p.centered T B₀ hr hb hk hy),
    abs_le.mp (T.expand α ht)]

include A₀ hr' hp
omit B₀ hr hb hk hy in
theorem mismatch (ht : t ∈ Icc 0 h) :
    |ψ (riseX X τ α t)-ψ (X (τ+t))-2*c*X (τ+h/2)*offset X τ α t| ≤
      (4*C*L^2+4*c*h)*h := by
  have hL := T.run.length.trans_le T.run.short
  have hc := zero_le_one.trans A₀.constant
  have hl : L ≤ 2*L := by linarith only [hL]
  have h₀ := T.line p.input ht
  have h₁ := (T.ref_bound ht).trans hl
  obtain ⟨v,hv,hw,he⟩ := between h₀ h₁
    (fun x hx => (A₀.diff x (hx.trans hr')).hasDerivAt)
  have h₂ := in_between hw (T.sample p.input ht) ((T.run.nearby (T.abscissa _ ht)).trans
    (show h ≤ 2*h by linarith only [T.run.length]))
  have h₃ : |deriv ψ v-2*c*X (τ+h/2)| ≤ 4*C*L^2+4*c*h := by
    have h₄ : v^2 ≤ (2*L)^2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hv _
    apply (abs_sub_le _ (2*c*v) _).trans
    rw [← mul_sub (2*c),abs_mul,abs_of_pos (show 0 < 2*c by positivity)]
    linarith only [A₀.slope v (hv.trans hr'),mul_le_mul_of_nonneg_left h₄ hc,
      mul_le_mul_of_nonneg_left h₂ hp.le]
  rw [he,← offset,← sub_mul,abs_mul]
  exact mul_le_mul h₃ (T.close p.input ht) (abs_nonneg _) ((abs_nonneg _).trans h₃)

theorem profile (ht : t ∈ Icc 0 h) :
    |Y t-ψ (riseX X τ α t)-Profile.linear (-2*c*(1-ν)*X (τ+h/2)) h t| ≤
      lineError c κ B C *(L^2*h+h^2) := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  have hc := zero_lt_one.trans_le A₀.constant
  have hB := zero_lt_one.trans_le B₀.constant
  have he := centering_pos hk hB hc
  have h₀ : |2*c*X (τ+h/2)*(offset X τ α t-(1-ν)*(t-h/2))| ≤
      2*c*L*(centeringError κ B C*L*h) := by
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2*c by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left T.run.bound (by positivity))
      (p.offset_center T B₀ hr hb hk hy ht) (abs_nonneg _) (by positivity)
  have h₁ := abs_le.mp (p.difference T B₀ hr hb ht)
  unfold disparity at h₁
  have h₂ := abs_le.mp (p.mismatch T A₀ hr' hp ht)
  rw [abs_le]
  unfold Profile.linear lineError
  constructor <;> linarith only [abs_le.mp h₀,h₁,h₂,
    show 0 ≤ (2*B+4*c)*L^2*h by positivity,
    show 0 ≤ (4*C+2*c*centeringError κ B C)*h^2 by positivity]

end Response

end Switching.Two.Paper
