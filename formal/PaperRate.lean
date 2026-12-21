module
public import MCSSStatementBase

public import PaperStraight

@[expose] public section

/-! The actual active duration of a straight leg is h+O(h²).
The estimate is uniform over the two arcs and over the shooting root. -/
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


def Mean (J : Shape F k) (x y h : ℝ) :=
  ∃ ξ ∈ Icc x y, y-x = activeSlope (J.v ξ)*h

theorem slope_inverse (ht : t < 1) : activeSlope (t/(2-t)) = t := by
  have hh : 0 < 2-t := by linarith
  have h₀ : wt (t/(2-t)) = 1/(2-t) := by unfold wt; field_simp; ring
  rw [activeSlope,h₀]
  field_simp

theorem Reference.mean (R₀ : Reference X g ψ c ν r K) (A₀ : Data g H ψ k c ν ν₁ β d)
    (hv : J.v = drift g ψ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {τ h}, Slice L τ h → Mean J (X τ) (X (τ+h)) h := by
  have ht : Tendsto X (𝓝 0) (𝓝 0) := by
    simpa only [R₀.zero] using (R₀.dx 0 (by simpa using R₀.radius.le)).continuousAt.tendsto
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.eventually A₀.local_speeds)
  filter_upwards [R₀.arc A₀,small_lt R₀.radius,small_lt hδ] with L A₁ hr hl τ h hs
  have hi (t : ℝ) (ht : t ∈ Icc τ (τ+h)) : |t| ≤ L :=
    abs_le.mpr ⟨hs.first.trans ht.1,ht.2.trans hs.last⟩
  have hh (t : ℝ) (ht : t ∈ Icc τ (τ+h)) := R₀.dx t ((hi t ht).trans hr.le)
  have h₀ : τ < τ+h := lt_add_of_pos_right _ hs.length
  obtain ⟨t,h₁,he⟩ := mvt (d := fun t => velocity g ψ (X t)) h₀
    (fun _ ht => (hh _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => hh _ (Ioo_subset_Icc_self ht))
  have hx := hi t (Ioo_subset_Icc_self h₁)
  have h₂ := (hb (mem_closedBall_zero_iff.mpr (show ‖t‖ ≤ δ from hx.trans hl.le))).2.1
  refine ⟨X t,⟨sub_nonneg.mp (A₁.forward (hi _ (left_mem_Icc.mpr h₀.le)) hx h₁.1.le).1,
    sub_nonneg.mp (A₁.forward hx (hi _ (right_mem_Icc.mpr h₀.le)) h₁.2.le).1⟩,?_⟩
  rw [hv,drift,slope_inverse h₂]
  simpa using he

theorem slope_lip (hu : 0 < u) (ht : 0 < t) :
    |activeSlope u-activeSlope t| ≤ 2*|u-t| := by
  have h₀ : activeSlope u-activeSlope t = 2*(u-t)/((1+u)*(1+t)) := by
    unfold activeSlope wt
    field_simp
    ring
  rw [h₀,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (show 0 < (1+u)*(1+t) by positivity)]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hu.le) (le_add_of_nonneg_right ht.le))

def timeError (B : ℝ) := 16*(band B+10)
theorem timeError_pos (hb : 0 < B) : 0 < timeError B := by
  have := band_pos hb
  unfold timeError
  positivity

namespace Straight
variable (S : Straight J P B L x y e₀ e₁)
include S

theorem rate (hL : L ≤ J.r) (ht : t ∈ Icc x y) :
    |activeSlope S.u-activeSlope (J.v t)| ≤ 2*(band B+10)*(y-x) := by
  have hx := S.trial.cell.low
  change |x| ≤ L at hx
  have hy : |y| ≤ L := by simpa using S.trial.cell.high
  have h₀ : |t| ≤ L := abs_le.mpr
    ⟨(abs_le.mp hx).1.trans ht.1,ht.2.trans (abs_le.mp hy).2⟩
  have hv : 0 < J.v t := by linarith only [(J.localv t (h₀.trans hL)).2.1]
  have h₁ := (J.slope x t (hx.trans hL) (h₀.trans hL)).2
  rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr ht.1)] at h₁
  apply (slope_lip S.speed.pos hv).trans
  have h₂ := abs_sub_le S.u (J.v x) (J.v t)
  rw [abs_sub_comm S.u (J.v x)] at h₂
  linarith only [S.near,h₁,h₂,ht.2]

theorem elapsed (hL : L ≤ J.r) (hr : Run ν L h x y z) (hm : Mean J x y h)
    (hb : 0 < B) :
    |live S.u (y-x)-h| ≤ timeError B*h^2 := by
  obtain ⟨t,ht,he⟩ := hm
  have h₀ : 1/8 ≤ activeSlope S.u := by
    rw [activeSlope,le_div_iff₀ S.speed.wp]
    linarith only [(wt_mem S.speed.pc).2,S.speed.1]
  have h₁ := (S.rate hL ht).trans (mul_le_mul_of_nonneg_left hr.front.le
    (show 0 ≤ 2*(band B+10) by have := band_pos hb; positivity))
  have h₂ : activeSlope S.u*live S.u (y-x) = y-x := by
    rw [activeSlope,live,← mul_assoc,div_mul_cancel₀ _ S.speed.wp.ne',S.speed.move]
  have h₃ : activeSlope S.u*|live S.u (y-x)-h| ≤ 2*(band B+10)*h*h := by
    rw [← abs_of_pos (show 0 < activeSlope S.u by linarith),← abs_mul,mul_sub,h₂,he,
      ← sub_mul,abs_mul,abs_of_pos hr.length,abs_sub_comm (activeSlope (J.v t))]
    exact mul_le_mul_of_nonneg_right h₁ hr.length.le
  unfold timeError
  linarith only [h₃,mul_le_mul_of_nonneg_right h₀ (abs_nonneg (live S.u (y-x)-h))]
end Straight

end Switching.Two.Paper
