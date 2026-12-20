import PaperClose
import PeakCompare
import MomentLocal

/-! From the analytic coordinates to the sharp estimates. The common
clock is used in all comparison statements. The final ball and switch
laws concern the original fields and original physical time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

open NegativeWords

def price (c ν ν₁ β : ℝ) (i : Kind) :=
  unitPrice i (β*(2*c*(1-ν))^2/12) (β*(2*c*ν*ν₁)^2/720)

def LimitingCost (G : Pair) (k : ℕ) (ν β K : ℝ) (i : Kind) : Prop :=
  ∀ S : NegativeWords G i, ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ Q : ℝ → ℝ,
    Curve ν Q ∧ (S.sub hσ).Converges Q ∧
    (∀ r : ℝ, 0 < r → Tendsto
      (fun n => (S.trip (σ n)).test (S.L (σ n)) (fun x => x^r)) atTop (𝓝 (moment Q r))) ∧
    highMomentLimit Q k ≤ Bstar ν k ∧
    highMomentLimit Q k ≤ Bstar ν k*(moment Q i.α/Astar ν i)^i.j ∧
    (S.Bounded k → 0 < highMomentLimit Q k) ∧
    (∃ E, (S.sub hσ).ScalarEnergy β E) ∧
    (S.Bounded k → ∀ E, (S.sub hσ).ScalarEnergy β E →
      K*(moment Q i.α)^i.j ≤ liminf ((S.sub hσ).cost E) atTop)

theorem limiting_cost {J : Shape G k} (A : Jet J) (i : Kind) :
    LimitingCost G k J.ν A.β (A.K i) i := by
  intro S
  obtain ⟨σ,hσ,Q,hQ,hc,hm,h₁,h₂,hp⟩ := S.moments J
  exact ⟨σ,hσ,Q,hQ,hc,hm,h₁,h₂,hp,(S.sub hσ).scalar_exists J _,
    fun hb _ hE => hc.scalar_cost A (hb.sub hσ) hE⟩

def CoarseCost (G : Pair) (β : ℝ) (i : Kind) : Prop :=
  ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip (shadow G) i.allows 0 b),
    b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
    0 < w.liveCount ∧ c₀*r^(i.j+2)/(w.liveCount:ℝ)^i.power ≤ β*w.energy

structure Conclusions (F G : Pair) (ξ : State → State)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  comparison : Key G k β d
  coarse : ∀ i, CoarseCost G β i
  scale : ∀ i, ScaleLaw G k i
  close : ClosingLaw F ξ
  moments : ∀ i, LimitingCost G k ν β (price c ν ν₁ β i) i
  sharp : ∀ i : Kind, SharpLaw F i.allows (gamma k i) (2*k+1) i.power
    (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i)

theorem Normal.conclusions (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) (hf : ∀ j, AnalyticAt ℝ (F j) 0) :
    Conclusions F (centered M ψ) ξ k c ν ν₁ β d := by
  obtain ⟨J,A,_,hv,_,hb,hd,h₁,h₂⟩ := N.parameters D B
  obtain ⟨C,ht,_⟩ := N.chart D hf
  have hk := (N.relative D).key J D.signs.2.2.2.1 D.signs.2.2.2.2
  have hp (i : Kind) : A.K i = price c ν ν₁ β i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hb,h₁,h₂]
  refine ⟨hk,fun i => J.flat.coarse i D.signs.2.2.2.1,
    hk.scale J D.signs.2.2.2.1 D.signs.2.2.2.2,N.close D B hf,?_,?_⟩
  · intro i
    simpa only [hv,hb,hp] using limiting_cost A i
  intro i
  simpa only [Jet.depth,Jet.threshold,hv,hd,hp] using C.sharp_law A i ht

end Switching.Two.Paper
