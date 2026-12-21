module
public import MCSSStatementBase

public import MomentNecessary

@[expose] public section

/-! Select a subsequence attaining the original limsup of normalized
depth, then extract its limiting curve and active count. -/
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

structure NecessaryLimit (S : NegativeWords F i) (A : Jet J)
    (Q : ℝ → ℝ) (μ z : ℝ) : Prop where
  curve : Curve J.ν Q
  moments : S.Converges Q
  rate : Tendsto (S.countScale k) atTop (𝓝 μ)
  depth : Tendsto (S.depthScale k) atTop (𝓝 z)
  positive : 0 < μ
  occupied : 0 < highMomentLimit Q k
  cap : highMomentLimit Q k ≤ Bstar J.ν k
  nonneg : 0 ≤ z
  gain : z ≤ A.d*highMomentLimit Q k-A.K i*(moment Q i.α)^i.j/μ^i.power
  comparison : A.d*highMomentLimit Q k-A.K i*(moment Q i.α)^i.j/μ^i.power ≤
    A.d*highMomentLimit Q k*(1-(A.criticalRate i/μ)^i.power)
  necessary : A.criticalRate i ≤ μ

theorem Converges.forces_from (hc : S.Converges Q) (A : Jet J) (p : LocalEstimate A i) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hg : Curve J.ν Q) (hz : Tendsto (S.depthScale k) atTop (𝓝 z))
    (hp : 0 < μ) (hμ : Tendsto (S.countScale k) atTop (𝓝 μ)) :
    NecessaryLimit S A Q μ z := by
  obtain ⟨hz',he⟩ := hc.priced_from A p h hb hz hμ
  obtain ⟨h₁,h₂⟩ := hc.bounds J
  have h₀ := hc.positive J hb
  have h₃ : z ≤ A.d*highMomentLimit Q k-A.K i*(NegativeWords.moment Q i.α)^i.j/μ^i.power := by
    rw [le_sub_comm,div_le_iff₀ (pow_pos hp _),mul_comm _ (μ^i.power)]
    exact he
  have h₄ := A.moment_charge i hp h₂
  have h₆ : 0 ≤ A.yieldRate i (μ^i.power) :=
    nonneg_of_mul_nonneg_left (hz'.trans (h₃.trans h₄)) h₀
  rw [A.critical_yield i hp,mul_right_comm] at h₄
  exact ⟨hg,hc,hμ,hz,hp,h₀,h₁,hz',h₃,h₄,A.critical_necessary i hp h₆⟩

theorem Converges.forces (hc : S.Converges Q) (A : Jet J) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hg : Curve J.ν Q) (hz : Tendsto (S.depthScale k) atTop (𝓝 z))
    (hp : 0 < μ) (hμ : Tendsto (S.countScale k) atTop (𝓝 μ)) :
    NecessaryLimit S A Q μ z :=
  hc.forces_from A (direct_estimate A i) h hb hg hz hp hμ

theorem necessary_from (S : NegativeWords F i) (A : Jet J) (p : LocalEstimate A i) (h : Key F k A.β A.d)
    (hb : S.Bounded k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ (Q : ℝ → ℝ) (μ : ℝ),
      NecessaryLimit (S.sub hσ) A Q μ (limsup (S.depthScale k) atTop) := by
  obtain ⟨τ,hτ,hz⟩ := S.depth_subseq J h A.βpos A.dpos
  obtain ⟨φ,hφ,μ,hp,hμ⟩ := (hb.sub hτ).scale_subseq J (h.scale J A.βpos A.dpos i)
  obtain ⟨σ,hσ,Q,hQ,hc,_⟩ := ((S.sub hτ).sub hφ).moments J
  exact ⟨_,hτ.comp (hφ.comp hσ),Q,μ,hc.forces_from A p h (((hb.sub hτ).sub hφ).sub hσ)
    hQ (hz.comp (hφ.comp hσ).tendsto_atTop) hp (hμ.comp hσ.tendsto_atTop)⟩

theorem necessary (S : NegativeWords F i) (A : Jet J) (h : Key F k A.β A.d)
    (hb : S.Bounded k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ (Q : ℝ → ℝ) (μ : ℝ),
      NecessaryLimit (S.sub hσ) A Q μ (limsup (S.depthScale k) atTop) :=
  S.necessary_from A (direct_estimate A i) h hb

theorem NecessaryLimit.bound (p : NecessaryLimit S A Q μ z)
    (hb : ∀ᶠ n in atTop, (S.countScale k n)^i.power ≤ M) :
    μ^i.power ≤ M ∧ 0 ≤ A.yieldRate i M ∧ z ≤ A.yieldRate i M*Bstar J.ν k := by
  have hu := le_of_tendsto (p.rate.pow i.power) hb
  have hm := A.yield_monotone i (pow_pos p.positive i.power) hu
  have h : z ≤ A.yieldRate i M*highMomentLimit Q k := by
    apply (p.gain.trans p.comparison).trans
    rw [← mul_right_comm,← A.critical_yield i p.positive]
    exact mul_le_mul_of_nonneg_right hm p.occupied.le
  have hy := nonneg_of_mul_nonneg_left (p.nonneg.trans h) p.occupied
  exact ⟨hu,hy,h.trans (mul_le_mul_of_nonneg_left p.cap hy)⟩

theorem bounded_depth_from (S : NegativeWords F i) (A : Jet J) (p : LocalEstimate A i) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hm : ∀ᶠ n in atTop, (S.countScale k n)^i.power ≤ M) :
    0 ≤ A.yieldRate i M ∧ limsup (S.depthScale k) atTop ≤ A.yieldRate i M*Bstar J.ν k := by
  obtain ⟨σ,hσ,Q,μ,hp⟩ := S.necessary_from A p h hb
  exact (hp.bound (hσ.tendsto_atTop.eventually hm)).2

theorem bounded_depth (S : NegativeWords F i) (A : Jet J) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hm : ∀ᶠ n in atTop, (S.countScale k n)^i.power ≤ M) :
    0 ≤ A.yieldRate i M ∧ limsup (S.depthScale k) atTop ≤ A.yieldRate i M*Bstar J.ν k :=
  S.bounded_depth_from A (direct_estimate A i) h hb hm

theorem unrestricted_depth (S : NegativeWords F i) (J : Shape F k)
    (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d) :
    0 ≤ limsup (S.depthScale k) atTop ∧ limsup (S.depthScale k) atTop ≤ d*Bstar J.ν k := by
  obtain ⟨τ,hτ,hz⟩ := S.depth_subseq J h hβ hd
  obtain ⟨σ,hσ,Q,_,hc,_,hb,_⟩ := (S.sub hτ).moments J
  obtain ⟨E,hE⟩ := ((S.sub hτ).sub hσ).scalar_exists J β
  obtain ⟨h₀,h₁,_⟩ := hc.equilibrium hE J h hβ hd (hz.comp hσ.tendsto_atTop)
  exact ⟨h₀,h₁.trans (mul_le_mul_of_nonneg_left hb hd.le)⟩

end NegativeWords

end Switching.Two
