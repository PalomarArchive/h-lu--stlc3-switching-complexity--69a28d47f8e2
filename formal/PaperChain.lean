module
public import MCSSStatementBase

public import PaperTolerance

@[expose] public section

/-! Finite concatenation along prescribed states. The construction
uses the same legs for every subsequent error estimate. -/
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


structure Chain (F : Pair) (i : Kind) (n : ℕ) (a b : State) where
  nodes : ℕ → State
  first : nodes 0 = a
  last : nodes n = b
  step : ∀ j, j < n → Trip F i.allows (nodes j) (nodes (j+1))

namespace Chain
variable (W : Chain F i n a₀ b₀)
def walk : (j : ℕ) → j ≤ n → Trip F i.allows (W.nodes 0) (W.nodes j)
  | 0, _ => .nil _
  | j+1, hj => (walk j (Nat.le_of_succ_le hj)).append (W.step j hj)

def rebase {a b : State} (v : Trip F i.allows a b) (ha : a = a₀) (hb : b = b₀) :
    Trip F i.allows a₀ b₀ := ha ▸ hb ▸ v

theorem rebase_score {a b : State} {v : Trip F i.allows a b}
    (p : Score i k β K L ε n h m C r v) (ha : a = a₀) (hb : b = b₀) :
    Score i k β K L ε n h m C r (rebase v ha hb) := by
  subst a₀ b₀
  exact p

def word : Trip F i.allows a₀ b₀ := rebase (W.walk n le_rfl) W.first W.last

def Fits (k : ℕ) (β K L ε : ℝ) (w Z : ℕ → ℝ) : Prop :=
  ∀ j, ∀ hj : j < n, LocalScore i k β K L ε n j (span L w j) (Z j) (W.step j hj)

variable {W} {Z : ℕ → ℝ}
theorem Fits.walk (p : W.Fits k β K L ε w Z) (j : ℕ) (hj : j ≤ n) :
    Score i k β K L ε j (∑ u ∈ Finset.range j, span L w u)
      (rawSum k 1 w Z L j) (rawSum 1 i.j w Z L j)
      (∑ u ∈ Finset.range j, edges n u) (W.walk j hj) := by
  induction j with
  | zero =>
    simpa only [rawSum,Finset.range_zero,Finset.sum_empty,Chain.walk] using
      Score.empty F i k β K L ε (W.nodes 0)
  | succ j ih =>
    have h₁ := (ih (Nat.le_of_succ_le hj)).append (p j hj)
    simpa only [rawSum,Finset.sum_range_succ,Chain.walk,pow_one,Nat.mul_one,span] using h₁

theorem Fits.score (p : W.Fits k β K L ε w Z) (G₀ : Grid f a b n w) :
    Score i k β K L ε n (L*(b-a)) (rawSum k 1 w Z L n)
      (rawSum 1 i.j w Z L n) 2 W.word := by
  have h₁ := p.walk n le_rfl
  rw [edge_total G₀.pos,show (∑ j ∈ Finset.range n, span L w j) = L*(b-a) by
    simp only [span,← Finset.mul_sum,G₀.total]] at h₁
  exact rebase_score h₁ W.first W.last

end Chain

end Switching.Two.Paper
