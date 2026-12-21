module
public import MCSSStatementBase

public import PaperPinned

@[expose] public section

/-! One active piece between each pair of reference nodes, with
zero scalar error at every node on each one-sided arc. -/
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

structure PinnedArc (J : Shape F k) (g : ℝ → ℝ → ℝ) (ψ X : ℝ → ℝ)
    (P L O : ℝ) (n : ℕ) (w : ℕ → ℝ) where
  leg : ∀ j, j < n → Straight J P 1 L
    (atNode X L O w j) (atNode X L O w (j+1)) 0 0
  speed : ∀ j (hj : j < n),
    ∃ t ∈ Ioo (atNode X L O w j) (atNode X L O w (j+1)),
      activeSlope (leg j hj).u = velocity g ψ t
  elapsed : ∀ j (hj : j < n), |(leg j hj).word.clock-span L w j| ≤ timeError 1*(span L w j)^2
  error : ∀ j (hj : j < n), (leg j hj).piece.On
    (fun p => |p.2.1| ≤ Straight.errConst 1*L*(span L w j)^2)

namespace PinnedArc
variable (W : PinnedArc J g ψ X P L O n w)

def chain (G₀ : Grid f a b n w) :
    Chain (scalar F) .interval n (endpoint X L O a) (endpoint X L O b) where
  nodes := fun j => (atNode X L O w j,0,0)
  first := by simp [atNode,stamp,endpoint,G₀.first]
  last := by simp [atNode,stamp,endpoint,G₀.last]
  step j hj := (W.leg j hj).word

theorem exists_arc (N : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (J : Shape (centered M ψ) k) (P : ℝ)
    (R₀ : Reference X g ψ c ν r K) (hv : J.v = drift g ψ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b O n w}, Grid f a b n w →
      (O = 0 ∨ O = L) → Sized .interval k P L X O n w →
      Nonempty (PinnedArc J g ψ X P L O n w) := by
  filter_upwards [straight_exists J P one_pos,N.zero_speed D₀ J P one_pos,
    R₀.mean D₀ hv,R₀.arc D₀,small_lt J.pos] with L he hh hm ha hl a b O n w G₀ ho hs
  have ht (j : ℕ) (hj : j < n) :
      Nonempty (Straight J P 1 L (atNode X L O w j) (atNode X L O w (j+1)) 0 0) := by
    have hr := G₀.run ha ho hj
    have hp := (hr.step.trans_le hr.segment.span).le
    apply he (hs j hj) hr.segment <;> rw [abs_zero] <;> positivity
  let S := fun j hj => Classical.choice (ht j hj)
  refine ⟨S,fun j hj => hh (S j hj),?_,fun j hj => (S j hj).err (G₀.run ha ho hj) one_pos⟩
  intro j hj
  rw [Straight.active]
  apply (S j hj).elapsed hl.le (G₀.run ha ho hj) _ one_pos
  rw [atNode,atNode,stamp_next]
  exact hm (G₀.slice ha.pos ho hj)
end PinnedArc

def pinnedPrice (A : Jet J) :=
  profilePrice A.β (Straight.errConst 1) (profileError A.k₂ 1)+
    (6*A.K .interval)*Straight.fifthError 1

theorem pinnedPrice_pos (A : Jet J) : 0 < pinnedPrice A := by
  have h₀ := timeError_pos one_pos
  have h₁ := A.Kpos .interval
  exact add_pos (price_pos A.βpos (Straight.errConst_pos one_pos) (profileError_pos _ one_pos))
    (by unfold Straight.fifthError; positivity)

theorem PinnedArc.fits (A : Jet J) (P : ℝ) (R₀ : Reference X g ψ c ν r K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (hv : J.v = drift g ψ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b O n w} (G₀ : Grid f a b n w),
      (O = 0 ∨ O = L) → ∀ W : PinnedArc J g ψ X P L O n w,
        (W.chain G₀).Fits k A.β (6*A.K .interval) L ε w (atMid X L O w) := by
  let D := pinnedPrice A*spanFactor .interval ν P
  obtain ⟨δ,ha⟩ := allowance he (timeError 1) (momentBound k (timeError 1)) D D
  have hh := timeError_pos one_pos
  have hb := pinnedPrice_pos A
  have hk := A.Kpos .interval
  filter_upwards [R₀.arc D₀,small_lt ha.pos,small_lt J.pos,R₀.mean D₀ hv,
    Run.tiny .interval J.order P R₀.active.1 ha.pos,
    pinned_model A P one_pos R₀.active.1 ha.pos] with L hL hl hr hm ht hp a b O n w G₀ ho W j hj
  let S := W.leg j hj
  have h₁ := G₀.run hL ho hj
  have h₂ : Mean J (atNode X L O w j) (atNode X L O w (j+1)) (span L w j) := by
    rw [atNode,atNode,stamp_next]
    exact hm (G₀.slice hL.pos ho hj)
  have h₃ := ht h₁ S.trial.grid
  have h₄ := h₁.short.trans hl.le
  have h₅ := S.model_cost A.βpos (show 0 < 6*A.K .interval by positivity)
    (profileError_pos A.k₂ one_pos) (show Continuous (S.pinnedModel A.k₂ (atMid X L O w j))
      by unfold Straight.pinnedModel pinned; fun_prop) (S.pinned_price A _)
    hr.le h₁ h₂ one_pos ha.pos ha.small h₄ (hp S h₁)
  change LocalScore .interval k A.β (6*A.K .interval) L ε n j _ _ S.word
  refine local_score (i := .interval) (F := scalar F) (v := S.word) h₁ J.order S.trial.grid hj he h₃
    hb hb ha S.one S.balance ?_ (S.moment_bound hr.le h₁ h₂ one_pos ha.pos h₄ h₃)
    (fun _ => h₅) ?_
  · apply (W.elapsed j hj).trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hh.le) h₁.length.le
  apply h₅.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hb.le ha.small) (sq_nonneg L)) (pow_pos h₁.length 5).le

end Switching.Two.Paper
