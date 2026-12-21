module
public import MCSSStatementBase

public import PaperEndCost

@[expose] public section

/-! Every cell of the equal-mass subdivision is realized by the
corresponding exact-duration endpoint triple. -/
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


structure EndArc (F : Pair) (X ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (r L O : ℝ) (n : ℕ) (w : ℕ → ℝ) where
  cell : ∀ j, j < n → EndCell F X ψ g r (stamp L O w j) (span L w j)

namespace EndArc
variable (W : EndArc F X ψ g r L O n w)

def chain (G₀ : Grid f a b n w) :
    Chain (scalar F) .ends n (endpoint X L O a) (endpoint X L O b) where
  nodes := fun j => (atNode X L O w j,0,0)
  first := by simp [atNode,stamp,endpoint,G₀.first]
  last := by simp [atNode,stamp,endpoint,G₀.last]
  step j hj := Chain.rebase (i := .ends) (W.cell j hj).word rfl
    (by rw [atNode,stamp_next])

theorem exists_arc (J : Shape F k) (R₀ : Reference X g ψ c ν r₀ K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (A₀ : CurveBounds g ψ c ν C R)
    (B₀ : RateBounds g (2*c*ν) B r) (hf : ∃ r, 0 < r ∧ Fall F ψ r)
    (hp : Horizontal (shadow F) g ψ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b O n w}, Grid f a b n w → (O = 0 ∨ O = L) →
      Nonempty (EndArc F X ψ g r L O n w) := by
  filter_upwards [small_pos,end_cells J R₀ D₀ A₀ B₀ hf hp] with L hL h₁ a b O n w G₀ ho
  exact ⟨⟨fun j hj => Classical.choice (h₁ (G₀.slice hL ho hj))⟩⟩

theorem fits (F : Pair) (P : ℝ) (R₀ : Reference X g ψ c ν r₀ K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (A₀ : CurveBounds g ψ c ν C R)
    (B₀ : RateBounds g (2*c*ν) B r) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b O n w} (G₀ : Grid f a b n w), (O = 0 ∨ O = L) →
      Sized .ends k P L X O n w → ∀ W : EndArc F X ψ g r L O n w,
      (W.chain G₀).Fits k β (β*(2*c*(1-ν))^2/12) L ε w (atMid X L O w) := by
  have hc := D₀.signs.1
  have hv := D₀.signs.2.1.1
  have hb := D₀.signs.2.2.2.1
  have hk : 0 < 2*c*ν := by positivity
  let D := 2*Response.lineError c (2*c*ν) B C
  have hd : 0 < D := mul_pos two_pos (Response.lineError_pos hc hk
    (zero_lt_one.trans_le B₀.constant) (zero_lt_one.trans_le A₀.constant))
  let D' := EndCell.levy c ν β D*spanFactor .ends ν P
  obtain ⟨δ,ha⟩ := allowance he 1 (momentBound k 1) D' D'
  filter_upwards [small_lt R₀.radius,small_lt A₀.radius,R₀.arc D₀,
    small_mul 2 B₀.radius,small_mul 2 A₀.radius,
    small_mul B (show (0:ℝ)<1/2 by norm_num),small_lt ha.pos,
    Run.tiny .ends D₀.order P hv ha.pos] with L hl hr hL h₁ h₂ h₃ h₄ ht
      a b O n w G₀ ho hg W j hj
  have hs := G₀.slice hL.pos ho hj
  have T := R₀.window A₀ hl.le hr.le hL hs
  have h₅ := hg j hj
  rw [atNode,stamp_next] at h₅
  have h₆ := ht T.run h₅
  have h₇ : B*span L w j ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hs.short (zero_le_one.trans B₀.constant)).trans h₃.le
  have hfit : (W.cell j hj).FitsLine c ν D L δ :=
    fun _ hu => (W.cell j hj).approximation T B₀ h₁.le h₇ hk A₀ h₂.le hc h₄.le h₆ hu
  have hh := hfit.score T hc hd hb D₀.order h₅ hj he h₆ (hs.short.trans h₄.le) ha
  rw [mid_eq]
  exact Chain.rebase_score hh rfl _
end EndArc

end Switching.Two.Paper
