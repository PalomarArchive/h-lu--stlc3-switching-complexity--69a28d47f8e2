module
public import MCSSStatementBase

public import PaperSampleResults

@[expose] public section

/-! Keep the prescribed active length separate from the active
clock of the actual segments, before and after joining adjacent falls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

structure Calibrated (i : Kind) (L₀ : ℝ) (v : Trip F i.allows a₀ b₀) : Prop where
  time : v.time = 2*v.clock-(b₀.1-a₀.1)
  fixed : i = .ends → v.clock = L₀

namespace Calibrated
variable {l : Trip F i.allows a₀ b₀} {v : Trip F i.allows b₀ c₀}

theorem append (hl : Calibrated i a l) (hv : Calibrated i b v) :
    Calibrated i (a+b) (l.append v) := by
  have hh : (l.append v).clock = l.clock+v.clock := l.append_active v _
  constructor
  · rw [Trip.append_time,hl.time,hv.time,hh]
    ring
  intro he
  rw [hh,hl.fixed he,hv.fixed he]

theorem rebase (hl : Calibrated i a l) {p q : State} (hp : a₀ = p) (hq : b₀ = q) :
    Calibrated i a (Chain.rebase l hp hq) := by
  subst p q
  exact hl

theorem chain {l : Chain F i n a₀ b₀}
    (hh : ∀ j, ∀ hj : j < n, Calibrated i (span L w j) (l.step j hj))
    (hG : Grid f a b n w) :
    Calibrated i (L*(b-a)) l.word := by
  have hw (j) (hj : j ≤ n) :
      Calibrated i (∑ u ∈ Finset.range j, span L w u) (l.walk j hj) := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,Chain.walk]
      exact ⟨by simp [Trip.time,Trip.clock,Trip.active,Trip.total], fun _ => rfl⟩
    | succ j ih =>
      rw [Finset.sum_range_succ,Chain.walk]
      exact (ih (Nat.le_of_succ_le hj)).append (hh j hj)
  rw [show L*(b-a) = ∑ j ∈ Finset.range n, span L w j by
    simp only [span,← Finset.mul_sum,hG.total]]
  exact (hw n le_rfl).rebase l.first l.last

end Calibrated

theorem EndArc.calibrated (l : EndArc F X ψ g r L O n w) (hG : Grid f a b n w) :
    Calibrated .ends (L*(b-a)) (l.chain hG).word := by
  apply Calibrated.chain _ hG
  intro j hj
  have h : Calibrated .ends (span L w j) (l.cell j hj).word :=
    ⟨(l.cell j hj).balance,fun _ => (l.cell j hj).duration⟩
  exact h.rebase (q := (atNode X L O w (j+1),0,0)) rfl (by rw [atNode,stamp_next])

theorem BlendArc.calibrated (l : BlendArc A ν P L O X f q n w) (hG : Grid f a b n w) :
    Calibrated .interval (L*(b-a)) (l.chain hG).word := by
  apply Calibrated.chain _ hG
  intro j hj
  exact ⟨(l.leg j hj).balance,fun h => by cases h⟩

theorem Tour.calibrated {Z : Partition} (v : Tour F i X L s Z) (hx : X 0 = 0)
    (hL : 0 < L) (hl : Calibrated i (L*(s/L-0)) v.left.word)
    (hr : Calibrated i (L*(1-s/L)) v.right.word) : Calibrated i L (v.word hx) := by
  have hm : Calibrated i 0 (v.middle.word i) :=
    ⟨(v.middle.score i 4 1 1 1 hL).time,fun _ => v.middle.free i _⟩
  have h' := (hl.append hm).append hr
  rw [show L*(s/L-0)+0+L*(1-s/L) = L by ring] at h'
  exact h'.rebase _ _

end Switching.Two.Paper
