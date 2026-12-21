module
public import MCSSStatementBase

public import PaperTraceJoint
public import PaperLaw
public import PaperFamily
public import PaperQuadData

@[expose] public section

/-! The joint scalar and active-clock conclusions for each displayed pair. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
open NegativeWords
variable {J₀ : Shape G k} {A₀ : Jet J₀} {S : NegativeWords G i}
  {Q : ℝ → ℝ} {V : ℕ → ℝ → ℝ}

def TraceLaw (M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  ∃ (J : Shape (centered M ψ) k) (A : Jet J),
    J.c₀ = c ∧ J.ν = ν ∧ A.ν₁ = ν₁ ∧ A.β = β ∧ A.d = d ∧
    (∀ i, A.K i = price c ν ν₁ β i) ∧
    ∀ (i : Kind) (S : NegativeWords (centered M ψ) i),
      (∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ Q, TraceLimit (S.sub hσ) g ψ c ν A Q) ∧
      (S.Bounded k → ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ (Q : ℝ → ℝ) (μ : ℝ),
        TraceLimit (S.sub hσ) g ψ c ν A Q ∧
        NecessaryLimit (S.sub hσ) A Q μ (limsup (S.depthScale k) atTop))

theorem Normal.trace_law (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (B₀ : Bounds c ν ν₁ β d) :
    TraceLaw M g ψ k c ν ν₁ β d := by
  obtain ⟨J,A₀,hc,hν,hn,hβ,hd,h₁,h₂⟩ := N.parameters D₀ B₀
  have hK : Key (centered M ψ) k A₀.β A₀.d := by
    rw [hβ,hd]
    exact (N.relative D₀).key J D₀.signs.2.2.2.1 D₀.signs.2.2.2.2
  have hp (i : Kind) : A₀.K i = price c ν ν₁ β i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hβ,h₁,h₂]
  refine ⟨J,A₀,hc,hν,hn,hβ,hd,hp,?_⟩
  intro i S
  obtain ⟨σ,hσ,Q,hQ,ha⟩ := S.limit J
  exact ⟨⟨σ,hσ,Q,N.trace_limit D₀ hc hν A₀ hβ (hp i) hQ ha⟩,
    N.joint D₀ hc hν A₀ hβ (hp i) hK S⟩

open Affine.Flow

theorem affine_trace :
    TraceLaw modes Affine.Flow.g Affine.Flow.ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) :=
  affine_normal.trace_law affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])

theorem quadratic_trace :
    TraceLaw Quad.modes Quad.g Quadratic.S 4 1 (1/2) (1/8) 1 (7/16) :=
  quadratic_normal.trace_law quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])

theorem family_trace (k : ℕ) (hk : 4 ≤ k) :
    TraceLaw (Family.fields k) Poly.g Poly.ψ k 1 (1/2) (1/2) 1 1 :=
  (family_normal k).trace_law (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc])

end Switching.Two.Paper
