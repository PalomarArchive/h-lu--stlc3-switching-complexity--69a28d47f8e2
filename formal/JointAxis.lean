module
public import MCSSStatementBase

public import AxisLimsup

@[expose] public section

/-! The physical limsup, all moments, and the sharp bounds on one subsequence. The second clause allows arbitrary words with no uniform bound on their lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory NegativeWords
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ Q : ℝ → ℝ} {k n : ℕ} {i : Kind} {c ν ν₁ β d x δ μ : ℝ}
  {J : Shape G k} {A : Jet J} {z T u : ℕ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords G i}

def JointAxis (F M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  ∃ (J : Shape (centered M ψ) k) (A : Jet J),
    J.c₀ = c ∧ J.ν = ν ∧ A.ν₁ = ν₁ ∧ A.β = β ∧ A.d = d ∧
    (∀ i, A.K i = price c ν ν₁ β i) ∧
    (∀ (i : Kind) (x : ℝ) (p : AxisSequence F i k x),
      Cstar ν d (price c ν ν₁ β i) k i ≤ x ∧
      limsup (physicalDepth k p.T p.z) atTop ∈
        Icc 0 (radiusProfile (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) i.power x) ∧
      ∃ (σ : ℕ → ℕ) (S : NegativeWords (centered M ψ) i) (Q : ℝ → ℝ) (μ δ : ℝ),
        Record k p.T p.z σ ∧ p.Selected S σ ∧ TraceLimit S g ψ c ν A Q ∧
        NecessaryLimit S A Q μ δ ∧ μ ≤ x/(i.m*2^(gamma k i)) ∧
        limsup (physicalDepth k p.T p.z) atTop * 2^(2*k+1) ≤ δ) ∧
    ∀ (i : Kind) (T z : ℕ → ℝ), Tendsto T atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, z n < 0 ∧ (0,0,z n) ∈ allReach F i.allows (T n)) →
      limsup (physicalDepth k T z) atTop ∈ Icc 0 (Rstar ν d k) ∧
      ∃ (σ : ℕ → ℕ) (S : NegativeWords (centered M ψ) i) (Q : ℝ → ℝ) (δ : ℝ),
        Record k T z σ ∧ S.z = z ∘ σ ∧ TraceLimit S g ψ c ν A Q ∧
        Tendsto (S.depthScale k) atTop (𝓝 δ) ∧
        limsup (physicalDepth k T z) atTop * 2^(2*k+1) ≤ δ ∧ δ ≤ d*highMomentLimit Q k

theorem Normal.joint_axis (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) (ha : ∀ j, AnalyticAt ℝ (F j) 0) :
    JointAxis F M g ψ k c ν ν₁ β d := by
  obtain ⟨J,A,hc,hν,hν₁,hβ,hd,h₁,h₂⟩ := N.parameters D B
  obtain ⟨C,_⟩ := N.chart D ha
  have hK : Key (centered M ψ) k A.β A.d := by
    rw [hβ,hd]
    exact (N.relative D).key J D.signs.2.2.2.1 D.signs.2.2.2.2
  have hp (i : Kind) : A.K i = price c ν ν₁ β i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hβ,h₁,h₂]
  refine ⟨J,A,hc,hν,hν₁,hβ,hd,hp,?_,?_⟩
  · intro i x p
    obtain ⟨σ,W,hr,hw⟩ := p.finite_record C A hK
    obtain ⟨τ,hτ,Q,μ,hq,hm⟩ := N.joint D hc hν A hβ (hp i) hK W hw.bounded
    have hs := hw.sub hτ
    have ht := hs.count_limit hm.rate
    have hi := i.mpos
    have hx : A.threshold i ≤ x := by
      rw [A.criticalRate_eq,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (hm.necessary.trans ht)
    have hu := p.depth_from C A (Selection.estimate N D A i hβ (hp i)) hK
    simp only [Jet.depth,Jet.threshold,hν,hd,hp] at hx hu
    obtain ⟨u,hu',hl⟩ := hs.limits
    exact ⟨hx,hu,_,_,Q,μ,_,hr.sub hτ,hs,hq,hm,ht,
      compare_limsup (hr.sub hτ) p.small hs.same hu' (fun n => (hl n).1) hm.depth⟩
  intro i T z ht hz
  obtain ⟨hl,σ,hr⟩ := physical_limsup C A hK ht hz
  obtain ⟨τ,W,hr',hw,u,hu,hl'⟩ := select_unrestricted C J hr ht hz
  obtain ⟨ρ,hρ,hδ⟩ := W.depth_subseq J hK A.βpos A.dpos
  obtain ⟨l,hl₀,Q,hQ,hg⟩ := (W.sub hρ).limit J
  have hs := hr'.sub (hρ.comp hl₀)
  have he := hδ.comp hl₀.tendsto_atTop
  have hq := N.trace_limit D hc hν A hβ (hp i) hQ hg
  obtain ⟨E,hE⟩ := hq.energy
  have hlim := ((hg.converges hQ).equilibrium hE J hK A.βpos A.dpos he).2.1
  rw [hd] at hlim
  simp only [Jet.depth,hν,hd] at hl
  have hsame : ((W.sub hρ).sub hl₀).z = z ∘ τ ∘ ρ ∘ l :=
    congrArg (fun f => f ∘ ρ ∘ l) hw
  exact ⟨hl,_,_,Q,_,hs,hsame,hq,he,
    compare_limsup hs ht hsame (hu.comp (hρ.comp hl₀).tendsto_atTop)
      (fun n => hl' (ρ (l n))) he,hlim⟩

open Affine.Flow

theorem affine_joint_axis :
    JointAxis Affine.fields modes Affine.Flow.g Affine.Flow.ψ
      4 (3/2) (2/3) (-17/3) (3/2) (369589791/1120) :=
  affine_normal.joint_axis affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Affine.analytic j _)

theorem quadratic_joint_axis :
    JointAxis Quadratic.fields Quad.modes Quad.g Quadratic.S 4 1 (1/2) (1/8) 1 (7/16) :=
  quadratic_normal.joint_axis quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Quadratic.analytic j _)

theorem family_joint_axis (k : ℕ) (hk : 4 ≤ k) :
    JointAxis (Family.fields k) (Family.fields k) Poly.g Poly.ψ k 1 (1/2) (1/2) 1 1 :=
  (family_normal k).joint_axis (family_data k hk) (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Family.analytic k j _)

end Switching.Two.Paper
