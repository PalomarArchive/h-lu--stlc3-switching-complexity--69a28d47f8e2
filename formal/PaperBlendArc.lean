module
public import MCSSStatementBase

public import PaperChain

@[expose] public section

/-! Constant-amplitude interpolation on a single signed arc. -/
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


def endpoint (X : ℝ → ℝ) (L O a : ℝ) : State := (X (L*a-O),0,0)

structure BlendArc (A : Jet J) (ν P L O : ℝ) (X f : ℝ → ℝ) (q n : ℕ) (w : ℕ → ℝ) where
  leg : ∀ j, j < n → Straight J P (nodeBound ν A.k₂) L
    (atNode X L O w j) (atNode X L O w (j+1))
    (displacement A.k₂ X f L O q n w j) (displacement A.k₂ X f L O q n w (j+1))

namespace BlendArc
variable (W : BlendArc A ν P L O X f q n w)

def chain (G₀ : Grid f a b n w) :
    Chain (scalar F) .interval n (endpoint X L O a) (endpoint X L O b) where
  nodes := fun j => (atNode X L O w j,displacement A.k₂ X f L O q n w j,0)
  first := by simp [atNode,stamp,endpoint,G₀.first]
  last := by simp [atNode,stamp,endpoint,G₀.last]
  step j hj := (W.leg j hj).word

theorem exists_arc (A : Jet J) (ν P : ℝ) (hf : Density f) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b O C q n w}, Grid f a b n w → Regular f C q n w →
      Arc X ν L → (O = 0 ∨ O = L) → 0 < q → C/q ≤ 1/2 →
      Sized .interval k P L X O n w → Nonempty (BlendArc A ν P L O X f q n w) := by
  filter_upwards [straight_exists J P (nodeBound_pos ν A.k₂)] with L hL
    a b O C q n w G₀ hr ha ho hq hc hs
  refine ⟨⟨fun j hj => Classical.choice ?_⟩⟩
  have h₁ := hr.prescribed G₀ hf ha ho hq hc hj A.k₂
  exact hL (hs j hj) (G₀.run ha ho hj).segment h₁.left h₁.right

theorem fits (A : Jet J) (P : ℝ) (R₀ : Reference X g ψ c ν r K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (hv : J.v = drift g ψ) (hf : Density f) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {a b O C q n w}
      (G₀ : Grid f a b n w) (_ : Regular f C q n w) (_ : O = 0 ∨ O = L),
      0 < q → C/q ≤ δ → ∀ W : BlendArc A ν P L O X f q n w,
        (W.chain G₀).Fits k A.β (A.K .interval) L ε w (atMid X L O w) := by
  let B := nodeBound ν A.k₂
  have hb : 0 < B := nodeBound_pos _ _
  have hh := timeError_pos hb
  let D := edgePrice A.β (Straight.errConst B) (A.K .interval)
  have hd : 0 < D := edgePrice_pos A.βpos (A.Kpos _) _
  obtain ⟨δ,ha⟩ := allowance he (timeError B) (momentBound k (timeError B))
    (Straight.interiorPrice A B*spanFactor .interval ν P) (D*spanFactor .interval ν P)
  refine ⟨min δ (1/2),lt_min ha.pos (by norm_num),?_⟩
  filter_upwards [R₀.arc D₀,small_lt ha.pos,small_lt J.pos,R₀.mean D₀ hv,
    Run.tiny .interval J.order P R₀.active.1 ha.pos,
    straight_model A P hb R₀.active.1 ha.pos] with L hL hl hr hm ht hm'
    a b O C q n w G₀ hreg ho hq hc W j hj
  let S := W.leg j hj
  have h₁ := G₀.run hL ho hj
  have h₂ : Mean J (atNode X L O w j) (atNode X L O w (j+1)) (span L w j) := by
    rw [atNode,atNode,stamp_next]
    exact hm (G₀.slice hL.pos ho hj)
  have h₃ := ht h₁ S.trial.grid
  have h₄ := h₁.short.trans hl.le
  have h₅ := hreg.prescribed G₀ hf hL ho hq (le_min_iff.mp hc).2 hj A.k₂
  change LocalScore .interval k A.β (A.K .interval) L ε n j _ _ S.word
  refine local_score (i := .interval) (F := scalar F) (v := S.word) h₁ J.order S.trial.grid hj he h₃
    (Straight.interiorPrice_pos A hb) hd ha S.one S.balance ?_
    (S.moment_bound hr.le h₁ h₂ hb ha.pos h₄ h₃) ?_ (S.boundary_cost A hb h₁)
  · erw [S.active]
    exact (S.elapsed hr.le h₁ h₂ hb).trans (by
      rw [sq,← mul_assoc]
      gcongr
      exact h₁.length.le)
  intro hi
  exact S.interior_cost A hr.le h₁ h₂ hb ha.pos ha.small h₄
    (hm' S h₁ h₂ (le_min_iff.mp hc).1 h₅ hi)
end BlendArc

end Switching.Two.Paper
