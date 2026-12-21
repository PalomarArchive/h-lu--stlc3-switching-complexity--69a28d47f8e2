module
public import MCSSStatementBase

public import SmoothDepth
public import PaperSampleResults

@[expose] public section

/-! Signed comparison for exact Section 5 words with fixed limiting density. No identification of these words with the output of a numerical search. -/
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

open Smoothing Physical

variable {ι : Type} [DecidableEq ι] {Z : ι → State → State} {D₀ : Coding Z F i.allows}

/-- Smoothing is held fixed as the length tends to zero. The allocation counts
prefix switches only. The actual time is the sum of the physical durations. -/
def SmoothedTable (D₀ : Coding Z F i.allows) (M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d e b : ℝ) : Prop :=
  let K := price c ν ν₁ β i
  let C := Cstar ν d K k i
  let μ := sampleRate k i (b*C)
  let q := blocks k i μ
  let E := K/μ^i.power * expense ν i (density i e)
  ∃ (W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0)
    (V : ℝ → ReturnWord (centered M ψ) i) (U : ℝ → ReturnWord F i)
    (B : ℝ) (R : ℝ → List (ι × ℝ)),
    Sampled (centered M ψ) g ψ (density i e) q k c ν ν₁ i W ∧
    Schedules D₀ k ν d E B q W V U R ∧
    (∀ᶠ L in 𝓝[>] 0, changes (R L) ≤ allocation i (q L)) ∧
    let τ := fun L => Physical.duration (R L)
    let index := fun L => (allocation i (q L):ℝ)*(τ L)^(gamma k i)/C
    Tendsto index (𝓝[>] 0) (𝓝 b) ∧
    Tendsto (fun L => optimalRef i (index L)) (𝓝[>] 0) (𝓝 (optimalRef i b)) ∧
    Tendsto (fun L => -(U L).z/(Rstar ν d k*(τ L)^(2*k+1)))
      (𝓝[>] 0) (𝓝 (signedModel i ν e b)) ∧
    signedModel i ν e b < optimalRef i b

theorem TypedSample.fixed_model {e : ℝ} (p : TypedSample D₀ M g ψ k c ν ν₁ β d)
    (D : Data g H ψ k c ν ν₁ β d) (he : 0 < e) (hb : 0 < b) :
    SmoothedTable D₀ M g ψ k c ν ν₁ β d e b := by
  unfold SmoothedTable
  intro K C μ q E
  have hν := D.signs.2.1.1
  have hd := D.signs.2.2.2.2
  have hK := D.price_positive i
  have hC : 0 < C := Cstar_pos hν hd hK k i
  have hμ : 0 < μ := div_pos
    (mul_pos (mul_pos hb hC) (Real.rpow_pos_of_pos (by norm_num) _)) i.mpos
  have hq := block_limit D.order i hμ
  obtain ⟨hf,⟨P,hP⟩,_⟩ := cost i hν he
  obtain ⟨W,hW,V,U,B,A,_,R,hR⟩ := p μ q hμ hq _ _ hf hP
  have h₁ := scaled_index hC (b := b) hq hR.physical
  refine ⟨W,V,U,B,R,hW,hR,?_,h₁,?_,scaled_height hν hd hK hb e hR.height hR.physical,
    signed_gap i hν he hb⟩
  · filter_upwards [hR.controls] with L hl
    rw [← Nat.cast_le (α := ℝ),allocation_cast]
    exact hl.2.2.1
  exact (tendsto_const_nhds.div (h₁.pow i.power) (pow_ne_zero _ hb.ne')).const_sub 1

theorem SamplingLaw.two_columns (p : SamplingLaw F M g H ψ k c ν ν₁ β d)
    (hb : 0 < b) :
    SmoothedTable (i := .ends) (discrete F) M g ψ k c ν ν₁ β d (1/2000) b ∧
    SmoothedTable (i := .interval) (interval F) M g ψ k c ν ν₁ β d (1/2000) b :=
  ⟨p.binary.fixed_model p.normalized.1 (by norm_num) hb,
    p.mixtures.fixed_model p.normalized.1 (by norm_num) hb⟩

open Affine.Flow in
theorem signed_examples (hb : 0 < b) :
    (SmoothedTable (i := .ends) (discrete Affine.fields) modes Affine.Flow.g Affine.Flow.ψ
      4 (3/2) (2/3) (-17/3) (3/2) (369589791/1120) (1/2000) b ∧
     SmoothedTable (i := .interval) (interval Affine.fields) modes Affine.Flow.g Affine.Flow.ψ
      4 (3/2) (2/3) (-17/3) (3/2) (369589791/1120) (1/2000) b) ∧
    (SmoothedTable (i := .ends) (discrete Quadratic.fields) Quad.modes Quad.g Quadratic.S
      4 1 (1/2) (1/8) 1 (7/16) (1/2000) b ∧
     SmoothedTable (i := .interval) (interval Quadratic.fields) Quad.modes Quad.g Quadratic.S
      4 1 (1/2) (1/8) 1 (7/16) (1/2000) b) :=
  ⟨affine_samples.two_columns hb,quadratic_samples.two_columns hb⟩

end Switching.Two.Paper
