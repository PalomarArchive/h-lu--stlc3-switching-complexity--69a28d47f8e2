module
public import MCSSStatementBase

public import PaperFall

@[expose] public section

/-! Assemble both reference arcs and the intervening downward leg.
The expected duration after returning to the axis is twice the active
duration. There are four possible exceptional cells. -/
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

variable {s : ℝ} {Z : Partition}

structure Tour (F : Pair) (i : Kind) (X : ℝ → ℝ) (L s : ℝ) (Z : Partition) where
  left : Chain (scalar F) i Z.n (endpoint X L 0 0) (endpoint X L 0 (s/L))
  middle : Bridge F X L s
  right : Chain (scalar F) i Z.p (endpoint X L L (s/L)) (endpoint X L L 1)

namespace Tour
variable (W : Tour F i X L s Z)

def word (hx : X 0 = 0) : Trip (scalar F) i.allows 0 0 :=
  Chain.rebase ((W.left.word.append (W.middle.word i)).append W.right.word)
    (by simp [endpoint,hx]) (by simp [endpoint,hx])

def Fits (k : ℕ) (β K ε : ℝ) : Prop :=
  W.left.Fits k β K L ε Z.l (atMid X L 0 Z.l) ∧
  W.right.Fits k β K L ε Z.r (atMid X L L Z.r)

variable {W}
theorem Fits.score (h : W.Fits k β K ε) (hx : X 0 = 0) (hL : 0 < L)
    (hZ : Z.Valid f (s/L) q C) :
    Score i k β K L ε (q+middleCount i) L
      (Z.raw X L k 1) (Z.raw X L 1 i.j) 4 (W.word hx) := by
  have hl := h.1.score hZ.left
  have hr := h.2.score hZ.right
  have hm := W.middle.score i k β K ε hL
  have hw := (hl.append hm).append hr
  have h₀ : atMid X L 0 Z.l = Z.leftMid X L := by
    ext j
    simp [atMid,Partition.leftMid]
  have h₁ : atMid X L L Z.r = Z.rightMid X L := rfl
  have h₂ : Z.n+middleCount i+Z.p = q+middleCount i := by have := hZ.count; omega
  rw [h₂,show L*(s/L-0)+0+L*(1-s/L) = L by ring,
    show (2:ℝ)+0+2 = 4 by norm_num,h₀,h₁,add_zero,add_zero] at hw
  exact Chain.rebase_score hw _ _

end Tour

/-- The summed estimates give a direct convergence criterion with a
single tolerance and no restrictions on the number of cells. -/
structure Errors (i : Kind) (k : ℕ) (β K L ε : ℝ) (q : ℕ)
    (X : ℝ → ℝ) (Z : Partition) (v : Trip (scalar F) i.allows 0 0) : Prop where
  count : v.pieces i = q+middleCount i
  elapsed : |v.time/(2*L)-1| ≤ ε
  high : |v.amplitude k/L^(2*k+1)-Z.raw X L k 1/L^(2*k+1)| ≤ ε
  paid : |β*v.energy/L^(2*k+1)-K*(Z.raw X L 1 i.j/L^(2*k+1))| ≤ 5*ε

theorem Tour.Fits.errors {W : Tour F i X L s Z} (h : W.Fits k β K ε)
    (hx : X 0 = 0) (hL : 0 < L) (hZ : Z.Valid f (s/L) q C) :
    Errors i k β K L ε q X Z (W.word hx) := by
  have hw := h.score hx hL hZ
  have ht : (W.word hx).time = 2*(W.word hx).clock := by simpa using hw.time
  refine ⟨hw.count,?_,?_,?_⟩
  · rw [ht,mul_div_mul_left _ _ two_ne_zero,div_sub_one hL.ne',abs_div,
      abs_of_pos hL,div_le_iff₀ hL]
    exact hw.clock
  · rw [← sub_div,abs_div,abs_of_pos (pow_pos hL _),div_le_iff₀ (pow_pos hL _),
      pow_succ L (2*k),← mul_assoc]
    exact hw.high
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (pow_pos hL _),
    div_le_iff₀ (pow_pos hL _),pow_succ L (2*k)]
  linarith only [hw.energy]

end Switching.Two.Paper
