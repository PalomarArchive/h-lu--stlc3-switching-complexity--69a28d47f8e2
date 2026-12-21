module
public import MCSSStatementBase

public import PaperNodes

@[expose] public section

/-! The displacement bounds needed by the constant-amplitude shooting
lemma and the leading boundary values of the centred quadratic. -/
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

variable {e₀ e₁ : ℝ}

def nodeBound (ν κ : ℝ) := 1+|κ| *(4/ν)^2

theorem nodeBound_pos (ν κ : ℝ) : 0 < nodeBound ν κ := by unfold nodeBound; positivity

theorem Run.bias_small (S : Run ν L h x y z) (N : Nominal h ε t)
    {v : ℝ} (hv : |v| ≤ extent x (y-x)) :
    |bias κ v t| ≤ nodeBound ν κ * extent x (y-x)*(y-x)^2 := by
  have hν := S.active.1
  have hd := S.step
  have hr := S.segment.positive
  have ht : t ≤ 4/ν*(y-x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hν]
    linarith only [S.rise,mul_le_mul_of_nonneg_right N.short hν.le]
  have h₁ := pow_le_pow_left₀ N.pos.le ht 2
  rw [mul_pow] at h₁
  rw [bias,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),
    abs_pow,abs_of_pos N.pos]
  apply (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (abs_nonneg κ)) (by norm_num : (0:ℝ) ≤ 12)) h₁ (sq_nonneg _) (by positivity)).trans
  unfold nodeBound
  linarith only [show 0 ≤ extent x (y-x)*(y-x)^2 by positivity,
    show 0 ≤ |κ| *extent x (y-x)*(4/ν)^2*(y-x)^2 by positivity]

structure Prescribed (ν κ L h x y z e₀ e₁ ε : ℝ) (interior : Prop) : Prop where
  left : |e₀| ≤ nodeBound ν κ*extent x (y-x)*(y-x)^2
  right : |e₁| ≤ nodeBound ν κ*extent x (y-x)*(y-x)^2
  start : interior → |e₀-bias κ z h| ≤ |κ| *(h+ε*L)*h^2
  finish : interior → |e₁-bias κ z h| ≤ |κ| *(h+ε*L)*h^2

theorem Regular.prescribed (H₀ : Regular f C q n w) (G : Grid f a b n w) (hf : Density f)
    (A : Arc X ν L) (ho : O = 0 ∨ O = L) (hq : 0 < q) (hc : C/q ≤ 1/2)
    (hj : j < n) (κ : ℝ) :
    Prescribed ν κ L (span L w j)
      (atNode X L O w j) (atNode X L O w (j+1)) (atMid X L O w j)
      (displacement κ X f L O q n w j) (displacement κ X f L O q n w (j+1)) (C/q)
      (0 < j ∧ j+1 < n) := by
  have S := G.run A ho hj
  have hn := H₀.nominal G hf A.pos hq hc hj (left_mem_Icc.mpr (G.ordered j hj).le)
  have hn' := H₀.nominal G hf A.pos hq hc hj (right_mem_Icc.mpr (G.ordered j hj).le)
  have he : 0 ≤ C/q := (abs_nonneg _).trans
    (H₀ j hj _ (left_mem_Icc.mpr (G.ordered j hj).le))
  let x := atNode X L O w j
  let y := atNode X L O w (j+1)
  have hx : |x| ≤ extent x (y-x) := le_max_left _ _
  have hy : |y| ≤ extent x (y-x) := by unfold extent; rw [add_sub_cancel]; exact le_max_right _ _
  have hp := nodeBound_pos ν κ
  have hr := S.segment.positive
  have hz : |(0:ℝ)| ≤ nodeBound ν κ*extent x (y-x)*(y-x)^2 := by
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg hp.le hr.le) (sq_nonneg _)
  have hx' : x ∈ Icc x y := left_mem_Icc.mpr (sub_nonneg.mp S.step.le)
  have hy' : y ∈ Icc x y := right_mem_Icc.mpr (sub_nonneg.mp S.step.le)
  refine ⟨?_,?_,?_,?_⟩
  · unfold displacement
    split
    · exact hz
    exact S.bias_small hn hx
  · unfold displacement
    split
    · exact hz
    exact S.bias_small hn' hy
  · intro h
    rw [disp_interior h.1 hj]
    exact bias_compare hn S.length he S.bound (S.nearby hx')
  intro h
  rw [disp_interior (Nat.succ_pos j) h.2]
  exact bias_compare hn' S.length he S.bound (S.nearby hy')

end Switching.Two.Paper
