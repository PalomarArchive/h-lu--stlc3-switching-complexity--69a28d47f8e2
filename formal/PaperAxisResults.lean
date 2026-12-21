module
public import MCSSStatementBase

public import PaperAxisSequence
public import PaperLocalBound

@[expose] public section

/-! Both finite-input classes, in the analytic coordinates of each pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open NegativeWords
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

variable {M₀ : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H₀ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {ν₁ : ℝ}

def AxisLimits (F G : Pair) (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  ∃ (J : Shape G k) (A : Jet J), J.ν = ν ∧ A.β = β ∧ A.d = d ∧
    (∀ i, A.K i = price c ν ν₁ β i) ∧
    ∀ (i : Kind) (x : ℝ) (p : AxisSequence F i k x),
      Cstar ν d (price c ν ν₁ β i) k i ≤ x ∧
      limsup (fun n => -p.z n/(p.T n)^(2*k+1)) atTop ∈
        Icc 0 (radiusProfile (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) i.power x) ∧
      ∃ (σ : ℕ → ℕ) (S : NegativeWords G i) (Q : ℝ → ℝ) (μ : ℝ),
        p.Selected S σ ∧ μ ≤ x/(i.m*2^(gamma k i)) ∧
        NecessaryLimit S A Q μ (limsup (S.depthScale k) atTop)

theorem Normal.axis_limits (N : Normal F M₀ φ ξ ω g H₀)
    (D : Data g H₀ ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j, AnalyticAt ℝ (F j) 0) :
    AxisLimits F (centered M₀ ψ) k c ν ν₁ β d := by
  obtain ⟨J,A₀,_,hv,_,hb,hd,h₁,h₂⟩ := N.parameters D B₀
  obtain ⟨C₀,_⟩ := N.chart D ha
  have hK := (N.relative D).key J D.signs.2.2.2.1 D.signs.2.2.2.2
  have hK' : Key (centered M₀ ψ) k A₀.β A₀.d := by rwa [hb,hd]
  have hp (i : Kind) : A₀.K i = price c ν ν₁ β i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hb,h₁,h₂]
  refine ⟨J,A₀,hv,hb,hd,hp,?_⟩
  intro i x p
  have hq : LocalEstimate A₀ i := Selection.estimate N D A₀ i hb (hp i)
  obtain ⟨ht,hs⟩ := p.limiting_from C₀ A₀ hq hK'
  have hu := p.depth_from C₀ A₀ hq hK'
  simp only [Jet.depth,Jet.threshold,hv,hd,hp] at ht hu
  exact ⟨ht,hu,hs⟩

open Affine.Flow

theorem affine_axis :
    AxisLimits Affine.fields (centered modes Affine.Flow.ψ) 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) :=
  affine_normal.axis_limits affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Affine.analytic j _)

theorem quadratic_axis :
    AxisLimits Quadratic.fields (centered Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1 (7/16) :=
  quadratic_normal.axis_limits quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Quadratic.analytic j _)

theorem family_axis (k : ℕ) (hk : 4 ≤ k) :
    AxisLimits (Family.fields k) (centered (Family.fields k) Poly.ψ) k 1 (1/2) (1/2) 1 1 :=
  (family_normal k).axis_limits (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Family.analytic k j _)

end Switching.Two.Paper
