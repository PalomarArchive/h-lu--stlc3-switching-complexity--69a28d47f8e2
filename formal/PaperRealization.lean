module
public import MCSSStatementBase

public import PaperSampling
public import PhysicalPolynomial

@[expose] public section

/-! Carry the selected mesh words through the true height dynamics
and the physical clock. -/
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
variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}
  {W : ℝ → Trip (scalar F) i.allows 0 0}
  {P₀ : ∀ L, Tour F i X L (s₀ L) (Z L) → Prop}

variable {E : ℝ}

structure Realization (F G : Pair) (i : Kind) (k : ℕ) (ν β d E : ℝ) (N : ℝ → ℕ)
    (W : ℝ → Trip (scalar G) i.allows 0 0) (V : ℝ → ReturnWord G i)
    (U : ℝ → ReturnWord F i) (B K : ℝ) : Prop where
  transverse : 0 < B
  constant : 0 < K
  sampled : Measured (i := i) k β E ν N W
  matched : ∀ᶠ L in 𝓝[>] 0, RealCopy (W L) (V L) ∧
    (U L).trip.labels = (W L).labels ∧
    0 < (U L).trip.len ∧ ((U L).trip.len:ℝ) ≤ i.m*N L+1 ∧
    (U L).e = (V L).e ∧ |(U L).e| ≤ B*L^(2*k+2) ∧
    |(U L).trip.time-(V L).trip.time| ≤ K*(V L).trip.time^2 ∧
    |(U L).z-(V L).z| ≤ K*|(V L).e|
  lifted : Tendsto (fun L => (V L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k))
  physical : Tendsto (fun L => (U L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1)
  height : Tendsto (fun L => (U L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k))

theorem Measured.realize (ha : Measured (i := i) k β E ν N W)
    (hcount : ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ ((W L).len:ℝ) ≤ i.m*N L+1)
    (J : Shape F k) (hβ : 0 < β) (hk : Key F k β d) (hc : ReturnTransfer F G i) :
    ∃ V U B K, Realization G F i k ν β d E N W V U B K := by
  obtain ⟨V,B,hB,hv,hz⟩ := hk.lift_limits J hβ W ha.time ha.high ha.cost
  have h₀ : ∀ᶠ L in 𝓝[>] 0, (V L).trip.time ≤ 4*L ∧ |(V L).e| ≤ B*L^(2*k+2) := by
    filter_upwards [ha.time,hv] with L ht hh
    rw [← hh.1.counts.1]
    exact ⟨ht.2,hh.2⟩
  have ht : Tendsto (fun L => (V L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1) :=
    ha.clock.congr' (hv.mono fun _ h => by rw [h.1.counts.1])
  obtain ⟨U,K,hK,hu,ht',hz'⟩ := hc.transfer_limits V h₀ ht hz
  refine ⟨V,U,B,K,hB,hK,ha,?_,hz,ht',hz'⟩
  filter_upwards [hu,hv,hcount] with L h₁ h₂ h₃
  have he := h₁.1.trans h₂.1.labels.symm
  have h₄ : (U L).trip.len = (W L).len := by rw [← Trip.labels_length,← Trip.labels_length,he]
  rw [h₄]
  exact ⟨h₂.1,he,h₃.1,h₃.2,h₁.2.2.1,by rw [h₁.2.2.1]; exact h₂.2,h₁.2.1,h₁.2.2.2⟩

def SampleLaw (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  Data g H ψ k c ν ν₁ β d ∧
    ∀ (i : Kind) (μ : ℝ) (N : ℝ → ℕ), 0 < μ →
    Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ) →
    ∀ (f : ℝ → ℝ) (P : ℝ≥0), Density f → LipschitzOnWith P f (Icc 0 1) →
    ∃ W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0,
      Sampled (centered M ψ) g ψ f N k c ν ν₁ i W ∧
      ∃ V U B K, Realization F (centered M ψ) i k ν β d
        (price c ν ν₁ β i/μ^i.power * expense ν i f) N W V U B K

theorem Normal.samples (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j, AnalyticAt ℝ (F j) 0) (hx : SectionLaw ξ) :
    SampleLaw F M g H ψ k c ν ν₁ β d := by
  refine ⟨D₀,?_⟩
  intro i μ N hμ hN f P hf hP
  obtain ⟨W,hw,h,hl⟩ := N₀.sampling D₀ B₀ hf hP i hμ hN
  obtain ⟨J,_⟩ := N₀.shape D₀ B₀
  have hk := (N₀.relative D₀).key J D₀.signs.2.2.2.1 D₀.signs.2.2.2.2
  exact ⟨W,hw,h.realize hl J D₀.signs.2.2.2.1 hk (N₀.returning D₀ ha hx i)⟩

end Switching.Two.Paper
