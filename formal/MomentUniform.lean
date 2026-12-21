module
public import MCSSStatementBase

public import MomentSubsequence

@[expose] public section

/-! From subsequences to uniform estimates on every negative word.
All the bounds hold before taking the inradius supremum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

namespace NegativeWords

theorem uniform_axis (J : Shape F k) (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d)
    (P : (L z : ℝ) → Trip F i.allows 0 (0,0,z) → Prop) (D : Prop)
    (hh : ∀ S : NegativeWords F i, (∀ n, P (S.L n) (S.z n) (S.trip n)) →
      D ∧ limsup (S.depthScale k) atTop ≤ B) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ z : ℝ, ∀ w : Trip F i.allows 0 (0,0,z), z < 0 →
      w.time = 2*L → P L z w → D ∧ -z/L^(2*k+1) ≤ B+ε := by
  by_contra h₀
  rw [not_eventually] at h₀
  obtain ⟨L,hL,hw⟩ := frequently_iff_seq_forall.mp h₀
  push Not at hw
  choose z w hz ht hp ha using hw
  let S : NegativeWords F i := ⟨z,L,w,hz,ht,hL⟩
  obtain ⟨h₁,h₂⟩ := hh S hp
  obtain ⟨σ,hσ,h₃⟩ := S.depth_subseq J h hβ hd
  have h₄ : B+ε ≤ limsup (S.depthScale k) atTop :=
    ge_of_tendsto h₃ (Eventually.of_forall fun n => (ha (σ n) h₁).le)
  linarith only [h₂,h₄,he]

theorem bounded_axis_from (A : Jet J) (h : Key F k A.β A.d) (i : Kind) (p : LocalEstimate A i)
    (hH : 0 < H) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ z : ℝ, ∀ w : Trip F i.allows 0 (0,0,z), z < 0 →
      w.time = 2*L → (w.len:ℝ)*L^(gamma k i) ≤ H ∧
      ((w.liveCount:ℝ)*L^(gamma k i))^i.power ≤ M →
      0 ≤ A.yieldRate i M ∧ -z/L^(2*k+1) ≤ A.yieldRate i M*Bstar J.ν k+ε := by
  apply uniform_axis J h A.βpos A.dpos
    (fun L _ w => (w.len:ℝ)*L^(gamma k i) ≤ H ∧ ((w.liveCount:ℝ)*L^(gamma k i))^i.power ≤ M)
    _ _ he
  intro S hs
  exact S.bounded_depth_from A p h ⟨H,hH,Eventually.of_forall fun n => (hs n).1⟩
    (Eventually.of_forall fun n => (hs n).2)

theorem bounded_axis (A : Jet J) (h : Key F k A.β A.d) (i : Kind)
    (hH : 0 < H) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ z : ℝ, ∀ w : Trip F i.allows 0 (0,0,z), z < 0 →
      w.time = 2*L → (w.len:ℝ)*L^(gamma k i) ≤ H ∧
      ((w.liveCount:ℝ)*L^(gamma k i))^i.power ≤ M →
      0 ≤ A.yieldRate i M ∧ -z/L^(2*k+1) ≤ A.yieldRate i M*Bstar J.ν k+ε :=
  bounded_axis_from A h i (direct_estimate A i) hH M he

theorem unrestricted_axis (J : Shape F k) (h : Key F k β d) (hβ : 0 < β)
    (hd : 0 < d) (i : Kind) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ z : ℝ, ∀ w : Trip F i.allows 0 (0,0,z), z < 0 →
      w.time = 2*L → -z/L^(2*k+1) ≤ d*Bstar J.ν k+ε := by
  have hh := uniform_axis J h hβ hd (i := i) (fun _ _ _ => True) True (B := d*Bstar J.ν k)
    (fun S _ => ⟨trivial,(S.unrestricted_depth J h hβ hd).2⟩) he
  exact hh.mono fun _ h z w hz ht => (h z w hz ht trivial).2

end NegativeWords

end Switching.Two
