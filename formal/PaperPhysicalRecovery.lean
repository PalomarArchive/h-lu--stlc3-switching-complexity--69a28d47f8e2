module
public import MCSSStatementBase

public import PaperFixedTail

@[expose] public section

/-! A common list of physical controls for all targets and all budgets
above a strict threshold. The binary and interval types remain separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Physical
open scoped Topology NNReal

variable {ι : Type} {Z : ι → State → State} {jP jM : ι}
  {F G M : Pair} {i : Kind} {k n : ℕ} {a b : State} {C : Alphabet}
  {T r x y c ν ν₁ β d : ℝ} {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}

def TypedRecovery [DecidableEq ι] (D : Coding Z F i.allows) (jP jM : ι)
    (M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  ∀ (x y r : ℝ), Cstar ν d (price c ν ν₁ β i) k i < x → x < y → 0 < r →
    r < radiusProfile (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) i.power x →
    let μ := sampleRate k i x
    let N := blocks k i μ
    ∃ (s : ℝ) (f : ℝ → ℝ) (P : ℝ≥0) (W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0)
      (V : ℝ → ReturnWord (centered M ψ) i) (U : ℝ → ReturnWord F i)
      (B : ℝ) (R : ℝ → List (ι × ℝ)),
      0 < s ∧ s < 1/2 ∧ Density f ∧ LipschitzOnWith P f (Icc 0 1) ∧
      Sampled (centered M ψ) g ψ f N k c ν ν₁ i W ∧
      Schedules D k ν d (price c ν ν₁ β i/μ^i.power * expense ν i f) B N W V U R ∧
      ∀ᶠ T in 𝓝[>] 0, ∀ q : ℕ, y ≤ (q:ℝ)*T^(gamma k i) →
        FixedTail Z jP jM (R (s*T)) (0,(U (s*T)).e,(U (s*T)).z) T q (r*T^(2*k+1))

theorem Recovery.typed [DecidableEq ι] (p : Recovery F M g H ψ k c ν ν₁ β d)
    (D : Coding Z F i.allows) (hz : ∀ j, Continuous (Z j))
    (hp : D.code jP = 1) (hm : D.code jM = -1) :
    TypedRecovery D jP jM M g ψ k c ν ν₁ β d := by
  intro x y r hx hy hr hr' μ N
  obtain ⟨s,f,P,W,V,U,B,K,hs,hs',hf,hP,hW,hu,hb⟩ := p.2 i x y r hx hy hr hr'
  obtain ⟨R,hR⟩ := hu.write D hz
  refine ⟨s,f,P,W,V,U,B,R,hs,hs',hf,hP,hW,hR,?_⟩
  exact hb.mono fun T ht q hq => (ht q hq).fixed D hz hp hm (hR.segments _).2.1

def topWeight : Weight := ⟨1,by norm_num⟩
def zeroWeight : Weight := ⟨0,by norm_num⟩

structure PhysicalRecovery (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  sampled : Recovery F M g H ψ k c ν ν₁ β d
  binary : TypedRecovery (i := .ends) (discrete F) true false M g ψ k c ν ν₁ β d
  mixtures : TypedRecovery (i := .interval) (interval F) topWeight zeroWeight M g ψ k c ν ν₁ β d

theorem Recovery.decode (p : Recovery F M g H ψ k c ν ν₁ β d)
    (hF : ∀ j, ContDiff ℝ 1 (F j)) :
    PhysicalRecovery F M g H ψ k c ν ν₁ β d :=
  ⟨p,p.typed (i := .ends) (discrete F) (fun j => (hF j).continuous) rfl rfl,
    p.typed (i := .interval) (interval F) (fun j => (blend_smooth hF j).continuous)
      (by norm_num [interval,topWeight]) (by norm_num [interval,zeroWeight])⟩

open Affine.Flow

theorem affine_physical :
    PhysicalRecovery Affine.fields modes Affine.Flow.g potential Affine.Flow.ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) :=
  affine_recovery.decode fun j => contDiff_iff_contDiffAt.mpr fun x =>
    (Affine.analytic j x).contDiffAt

theorem quadratic_physical :
    PhysicalRecovery Quadratic.fields Quad.modes Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8)
      1 (7/16) :=
  quadratic_recovery.decode fun j => contDiff_iff_contDiffAt.mpr fun x =>
    (Quadratic.analytic j x).contDiffAt

theorem family_physical (k : ℕ) (hk : 4 ≤ k) :
    PhysicalRecovery (Family.fields k) (Family.fields k) Poly.g (Poly.H k) Poly.ψ
      k 1 (1/2) (1/2) 1 1 :=
  (family_recovery k hk).decode fun j => contDiff_iff_contDiffAt.mpr fun x =>
    (Family.analytic k j x).contDiffAt

end Switching.Two.Paper
