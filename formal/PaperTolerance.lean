module
public import MCSSStatementBase

public import PaperScore

@[expose] public section

/-! A common tolerance for the time, moment and energy errors in
one cell. The same argument covers the two alphabets. -/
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


structure Allowance (ε δ C R B D : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  clock : C*δ ≤ ε
  moment : R*δ ≤ ε
  interior : B*δ ≤ ε
  edge : D*δ ≤ ε

theorem allowance (he : 0 < ε) (C R B D : ℝ) : ∃ δ, Allowance ε δ C R B D := by
  let M := 1+|C|+|R|+|B|+|D|
  have hm : 0 < M := by unfold M; positivity
  let δ := min 1 (ε/M)
  have hd : 0 < δ := lt_min one_pos (div_pos he hm)
  have hb (t : ℝ) (ht : t ≤ M) : t*δ ≤ ε := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht hd.le).trans ((le_div_iff₀ hm).mp (min_le_right _ _))
  refine ⟨δ,hd,min_le_left _ _,hb _ ?_,hb _ ?_,hb _ ?_,hb _ ?_⟩ <;> unfold M <;>
    linarith only [abs_nonneg C,abs_nonneg B,abs_nonneg R,abs_nonneg D,le_abs_self C,
      le_abs_self D,le_abs_self R,le_abs_self B]

theorem local_cost (hr : Run ν L h x y z) (hk : 4 ≤ k) (hg : Two.Grid i k P L (y-x))
    (hj : j < n) (hδ : 0 < δ) (he : 0 < ε) (hs : h ≤ δ*L) (hb : 0 < B) (hd : 0 < D)
    (h₁ : B*spanFactor i ν P*δ ≤ ε) (h₂ : D*spanFactor i ν P*δ ≤ ε)
    (hi : 0 < j ∧ j+1 < n → r ≤ B*δ*L^2*h^i.j) (hc : r ≤ D*L^2*h^i.j) :
    r ≤ ε*L^(2*k)*(h+edges n j*L) := by
  have hL := hr.length.trans_le hr.short
  have hh := hr.length
  have h₀ := hr.cost hg hk
  have hw := edges_nonneg n j
  by_cases ht : 0 < j ∧ j+1 < n
  · apply (hi ht).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hw hL.le))
      (show 0 ≤ ε*L^(2*k) by positivity))
    linarith only [mul_le_mul_of_nonneg_left h₀ (mul_pos hb hδ).le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L^(2*k)*h by positivity)]
  have h₃ : L ≤ h+edges n j*L :=
    (le_mul_of_one_le_left hL.le (edge_weight hj ht)).trans (le_add_of_nonneg_left hh.le)
  apply hc.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ε*L^(2*k) by positivity))
  have h₄ : 0 ≤ spanFactor i ν P := by
    have := hr.active.1
    unfold spanFactor
    positivity
  linarith only [mul_le_mul_of_nonneg_left h₀ hd.le, mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ L^(2*k)*L by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ D*spanFactor i ν P*L^(2*k) by positivity)]

theorem local_score {v : Trip F i.allows a₀ b₀}
    (hr : Run ν L h x y z) (hk : 4 ≤ k) (hg : Two.Grid i k P L (y-x))
    (hj : j < n) (he : 0 < ε) (hs : h ≤ δ*L) (hb : 0 < B) (hd : 0 < D)
    (ha : Allowance ε δ C R (B*spanFactor i ν P) (D*spanFactor i ν P))
    (hn : v.pieces i = 1) (ht : v.time = 2*v.clock-(b₀.1-a₀.1))
    (hclock : |v.clock-h| ≤ C*δ*h)
    (hmoment : |v.amplitude k-z^(2*k)*h| ≤ R*δ*L^(2*k)*h)
    (hi : 0 < j ∧ j+1 < n → |β*v.energy-K*z^2*h^i.j| ≤ B*δ*L^2*h^i.j)
    (hc : |β*v.energy-K*z^2*h^i.j| ≤ D*L^2*h^i.j) :
    LocalScore i k β K L ε n j h z v := by
  have hh := hr.length
  have hL := hh.trans_le hr.short
  refine ⟨hn,ht,hclock.trans (mul_le_mul_of_nonneg_right ha.clock hh.le),
    hmoment.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha.moment (by positivity)) hh.le),?_⟩
  rw [← mul_assoc K]
  exact local_cost hr hk hg hj ha.pos he hs hb hd ha.interior ha.edge hi hc

end Switching.Two.Paper
