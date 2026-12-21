module
public import MCSSStatementBase

public import PaperSlice

@[expose] public section

/-! The shared node displacement (5.3). Each endpoint of each arc is
set to zero. Both neighbouring cells use the very same interior value. -/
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


def nominal (f : ℝ → ℝ) (q : ℕ) (L t : ℝ) := L/(q*f t)
def bias (κ x h : ℝ) := κ*x/12*h^2
def displacement (κ : ℝ) (X f : ℝ → ℝ) (L O : ℝ) (q n : ℕ) (w : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  if j = 0 ∨ j = n then 0 else bias κ (atNode X L O w j) (nominal f q L (w j))

@[simp] theorem disp_first : displacement κ X f L O q n w 0 = 0 := by simp [displacement]
@[simp] theorem disp_last : displacement κ X f L O q n w n = 0 := by simp [displacement]

theorem disp_interior (hj : 0 < j) (hn : j < n) :
    displacement κ X f L O q n w j =
      κ * X (L*w j-O) / 12 * (L/(q*f (w j)))^2 := by
  simp only [displacement,hj.ne',hn.ne,or_self,ite_false]
  rfl

structure Nominal (h ε t : ℝ) : Prop where
  pos : 0 < t
  short : t ≤ 2*h
  near : |t-h| ≤ 2*ε*h

theorem nominal_bound (ht : 0 < t) (hε : ε ≤ 1/2) (hn : |h/t-1| ≤ ε) :
    Nominal h ε t := by
  have hx : |h-t| ≤ ε*t := by
    rw [show h/t-1 = (h-t)/t by field_simp,abs_div,abs_of_pos ht,div_le_iff₀ ht] at hn
    exact hn
  have he := (abs_nonneg _).trans hn
  have hb : t ≤ 2*h := by linarith only [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right hε ht.le]
  refine ⟨ht,hb,?_⟩
  rw [abs_sub_comm]
  exact hx.trans ((mul_le_mul_of_nonneg_left hb he).trans_eq (by ring))

theorem Regular.nominal (H₀ : Regular f C q n w) (G : Grid f a b n w) (hf : Density f)
    (hL : 0 < L) (hq : 0 < q) (hc : C/q ≤ 1/2) (hj : j < n)
    (ht : t ∈ Icc (w j) (w (j+1))) :
    Nominal (span L w j) (C/q) (Paper.nominal f q L t) := by
  have hp := hf.pos _ (G.cell hj ht)
  have hh := H₀.duration hf G hL hq hj
    (show L*t ∈ Icc (L*w j) (L*w (j+1)) from
      ⟨mul_le_mul_of_nonneg_left ht.1 hL.le,mul_le_mul_of_nonneg_left ht.2 hL.le⟩)
  apply nominal_bound (by unfold Paper.nominal; positivity) hc
  rwa [span,stepSize,mul_sub]

theorem Nominal.delta (N : Nominal h ε t) (hh : 0 < h) :
    |t^2-h^2| ≤ 6*ε*h^2 := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos N.pos hh)]
  have h₁ : t+h ≤ 3*h := by linarith [N.short]
  exact (mul_le_mul h₁ N.near (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem bias_compare {u : ℝ} (N : Nominal h ε t) (hh : 0 < h) (he : 0 ≤ ε)
    (hz : |z| ≤ L) (hu : |u-z| ≤ h) :
    |bias κ u t-bias κ z h| ≤ |κ| *(h+ε*L)*h^2 := by
  have hL := (abs_nonneg _).trans hz
  have h₁ : |(u-z)*t^2| ≤ h*(2*h)^2 := by
    rw [abs_mul,abs_pow,abs_of_pos N.pos]
    exact mul_le_mul hu (pow_le_pow_left₀ N.pos.le N.short _) (sq_nonneg _) hh.le
  have h₂ : |z*(t^2-h^2)| ≤ L*(6*ε*h^2) := by
    rw [abs_mul]
    exact mul_le_mul hz (N.delta hh) (abs_nonneg _) hL
  rw [show bias κ u t-bias κ z h = κ*((u-z)*t^2+z*(t^2-h^2))/12 by unfold bias; ring,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),div_le_iff₀ (by norm_num : (0:ℝ)<12)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg κ)).trans
  linarith only [show 0 ≤ |κ| *h^3 by positivity,show 0 ≤ |κ| *ε*L*h^2 by positivity]

end Switching.Two.Paper
