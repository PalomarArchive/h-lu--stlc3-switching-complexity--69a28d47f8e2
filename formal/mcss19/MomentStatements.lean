import MomentOnly

/-! Lemmas 4.1 and 4.2 with the quantifiers on curves and sequences separated. The second bound is valid on any subsequence satisfying the stated moment condition. -/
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

open NegativeWords

def Moments41 (G : Pair) (k : ℕ) (ν : ℝ) : Prop :=
  ∀ (i : Kind) (S : NegativeWords G i), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ Q : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Q s-Q t| ≤ ν*|s-t|) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X (σ n) t|^p)
      atTop (𝓝 (∫ t in (0:ℝ)..1, Q t^p))) ∧
    let A := ∫ t in (0:ℝ)..1, Q t^i.α
    let B := ∫ t in (0:ℝ)..1, Q t^(2*k)
    B ≤ Bstar ν k ∧ B ≤ Bstar ν k*(A/Astar ν i)^i.j ∧
    (∀ N T, FiniteScale (S.sub hσ) k N T → 0 < B)

def Local42 (G : Pair) (k : ℕ) (c ν ν₁ β : ℝ) : Prop :=
  ∀ (i : Kind) (S : NegativeWords G i),
    (∃ E, S.ScalarEnergy β E) ∧
    ∀ (E : ℕ → ℝ) (A : ℝ), S.ScalarEnergy β E →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^i.α) atTop (𝓝 A) →
      (∃ B : ℝ, ∀ᶠ n in atTop, S.countScale k n ≤ B) →
      price c ν ν₁ β i*A^i.j ≤
        liminf (fun n => ((S.trip n).liveCount:ℝ)^i.power*E n/(S.L n)^(i.j+2)) atTop

theorem TraceLaw.moments41 (p : TraceLaw M g ψ k c ν ν₁ β d) :
    Moments41 (centered M ψ) k ν := by
  obtain ⟨J₀,A₀,_,_,_,_,_,_,h⟩ := p
  intro i S
  obtain ⟨σ,hσ,Q,hQ⟩ := (h i S).1
  exact ⟨σ,hσ,Q,fun _ ht => (hQ.curve.range ht).1,hQ.curve.left,hQ.curve.right,hQ.curve.lip,
    hQ.moments,hQ.bound,hQ.ratio,fun _ _ h => hQ.occupied (h.bounded J₀.order)⟩

theorem Local42.of_budget {S : NegativeWords G i} {N : ℕ → ℕ} {T E : ℕ → ℝ}
    (h : Local42 G k c ν ν₁ β) (hk : 4 ≤ k) (hb : FiniteScale S k N T)
    (hE : S.ScalarEnergy β E)
    (ha : Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^i.α) atTop (𝓝 a)) :
    price c ν ν₁ β i*a^i.j ≤ liminf (S.cost E) atTop :=
  (h i S).2 E a hE ha (count_bounded (hb.bounded hk))

theorem Normal.moments (N₀ : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (h : TraceLaw M g ψ k c ν ν₁ β d) :
    Moments41 (centered M ψ) k ν ∧ Local42 (centered M ψ) k c ν ν₁ β := by
  refine ⟨h.moments41,?_⟩
  obtain ⟨J₀,_⟩ := h
  intro i S
  refine ⟨S.scalar_exists J₀ _,?_⟩
  rintro E A hE hA ⟨_,hb⟩
  exact Selection.from_low N₀ D₀ J₀ hA hb hE

open Affine.Flow

theorem affine_moments :
    Moments41 (centered modes Affine.Flow.ψ) 4 (2/3) ∧
    Local42 (centered modes Affine.Flow.ψ) 4 (3/2) (2/3) (-17/3) (3/2) :=
  affine_normal.moments affine_data affine_trace

theorem quadratic_moments :
    Moments41 (centered Quad.modes Quadratic.S) 4 (1/2) ∧
    Local42 (centered Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1 :=
  quadratic_normal.moments quadratic_data quadratic_trace

theorem family_moments (k : ℕ) (hk : 4 ≤ k) :
    Moments41 (centered (Family.fields k) Poly.ψ) k (1/2) ∧
    Local42 (centered (Family.fields k) Poly.ψ) k 1 (1/2) (1/2) 1 :=
  (family_normal k).moments (family_data k hk) (family_trace k hk)

end Switching.Two.Paper
