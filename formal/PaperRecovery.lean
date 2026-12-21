module
public import MCSSStatementBase

public import PaperBudget

@[expose] public section

/-! Recover all strict subradii by a single fixed positive Lipschitz
density and one explicit integer rounding rule. -/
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
variable {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def Recovery (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  Data g H ψ k c ν ν₁ β d ∧
  ∀ (i : Kind) (x y r : ℝ), Cstar ν d (price c ν ν₁ β i) k i < x → x < y → 0 < r →
    r < radiusProfile (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) i.power x →
    let μ := sampleRate k i x
    let N := blocks k i μ
    ∃ (s : ℝ) (f : ℝ → ℝ) (P : ℝ≥0) (W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0)
      (V : ℝ → ReturnWord (centered M ψ) i) (U : ℝ → ReturnWord F i) (B K : ℝ),
      0 < s ∧ s < 1/2 ∧ Density f ∧ LipschitzOnWith P f (Icc 0 1) ∧
      Sampled (centered M ψ) g ψ f N k c ν ν₁ i W ∧
      Realization F (centered M ψ) i k ν β d (price c ν ν₁ β i/μ^i.power * expense ν i f)
        N W V U B K ∧
      ∀ᶠ T in 𝓝[>] 0, ∀ q : ℕ, y ≤ (q:ℝ)*T^(gamma k i) →
        Prefix (U (s*T)) T q (r*T^(2*k+1))

theorem Data.price_positive (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) :
    0 < price c ν ν₁ β i := by
  obtain ⟨hc,⟨hν,hν'⟩,hν₁,hβ,_⟩ := D₀.signs
  have hu := sub_pos.mpr hν'
  cases i <;> simp only [price,unitPrice] <;> positivity

theorem SampleLaw.recovery (p : SampleLaw F M g H ψ k c ν ν₁ β d)
    (hc : ClosingLaw F ξ) (hξ : SectionLaw ξ) :
    Recovery F M g H ψ k c ν ν₁ β d := by
  have hk := p.1.order
  have hν := p.1.signs.2.1.1
  have hd := p.1.signs.2.2.2.2
  refine ⟨p.1,?_⟩
  intro i x y r hx hy hr hr' μ N
  have hK := p.1.price_positive i
  have hx' := (Cstar_pos hν hd hK k i).trans hx
  have hμ : 0 < μ := div_pos (mul_pos hx' (Real.rpow_pos_of_pos (by norm_num) _)) i.mpos
  have hN := block_limit hk i hμ
  obtain ⟨f,P,s,δ,hf,hP,hs,hδ,ht,hm,hz⟩ := sample_tune hk hν hd hK hx hy hr'
  obtain ⟨W,hw,V,U,B,K,hu⟩ := p.2 i μ N hμ hN f P hf hP
  exact ⟨s,f,P,W,V,U,B,K,hs,by linarith only [ht,mul_pos hδ hs],
    hf,hP,hw,hu,hu.with_budget hc hξ hk hN hs hδ ht hm hr hz⟩

end Switching.Two.Paper
