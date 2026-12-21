module
public import MCSSStatementBase

public import PaperMerge
public import PaperDensity

@[expose] public section

/-! The mesh, the interpolating legs and the limiting integrals are
witnesses of the same theorem. Counts hold before conversion of time. -/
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

def Sampled (F : Pair) (g : ℝ → ℝ → ℝ) (ψ f : ℝ → ℝ) (N : ℝ → ℕ)
    (k : ℕ) (c ν ν₁ : ℝ) : (i : Kind) → (ℝ → Trip (scalar F) i.allows 0 0) → Prop
  | .ends, W =>
    ∃ X r₀ K, ∃ R₀ : Reference X g ψ c ν r₀ K, ∃ s₀ Z C, Mesh X ψ f N s₀ Z C ∧
    ∃ r : ℝ, 0 < r ∧ ∃ U : ℝ → Trip (scalar F) Kind.ends.allows 0 0,
      Selected R₀.zero (EndPlan F X ψ f g r C N s₀ Z) U ∧
      ∀ᶠ L in 𝓝[>] 0, Merged (U L) (W L)
  | .interval, W =>
    ∃ (J : Shape F k) (A : Jet J), J.v = drift g ψ ∧ A.k₂ = 2*c*ν*ν₁ ∧
    ∃ X r K, ∃ R₀ : Reference X g ψ c ν r K, ∃ s₀ Z C, Mesh X ψ f N s₀ Z C ∧
    ∃ P : ℝ, 0 < P ∧ Selected R₀.zero (BlendPlan A ν P C X f N s₀ Z) W

theorem Normal.endpoint_attainment (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    {b₀ : ℝ≥0} (hf : Density f) (hb : LipschitzOnWith b₀ f (Icc 0 1))
    (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .ends)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ W : ℝ → Trip (scalar (centered M ψ)) Kind.ends.allows 0 0,
      Sampled (centered M ψ) g ψ f N k c ν ν₁ .ends W ∧
      Measured (i := .ends) k β
        (β*(2*c*(1-ν))^2/12/μ^2 * expense ν .ends f) ν N W ∧
      ∀ᶠ L in 𝓝[>] 0, (W L).len ≤ 2*N L+1 := by
  obtain ⟨J,_⟩ := N₀.shape D₀ B₀
  obtain ⟨X,r₀,K,R₀,s₀,Z,C,G₀,r,hr,U,hU,h⟩ := N₀.endpoint_sampling D₀ B₀ hf hb hμ hN
  obtain ⟨W,hm,hw⟩ := h.merge J
  exact ⟨W,⟨X,r₀,K,R₀,s₀,Z,C,G₀,r,hr,U,hU,hm.mono fun _ hh => hh.1⟩,
    hw,hm.mono fun _ hh => hh.2⟩

theorem Normal.sampling (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    {b₀ : ℝ≥0} (hf : Density f) (hb : LipschitzOnWith b₀ f (Icc 0 1))
    (i : Kind) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0,
      Sampled (centered M ψ) g ψ f N k c ν ν₁ i W ∧
      Measured (i := i) k β (price c ν ν₁ β i/μ^i.power * expense ν i f) ν N W ∧
      ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ ((W L).len:ℝ) ≤ i.m*N L+1 := by
  cases i
  · obtain ⟨W,hW,h,hl⟩ := N₀.endpoint_attainment D₀ B₀ hf hb hμ hN
    refine ⟨W,hW,h,?_⟩
    filter_upwards [h.time,hl] with L ht hs
    refine ⟨ht.1,?_⟩
    change ((W L).len:ℝ) ≤ 2*N L+1
    exact_mod_cast hs
  obtain ⟨J,A,hv,hk,X,r,K,R₀,s₀,Z,C,G₀,P,hP,W,hW,h,hl⟩ :=
    N₀.blend_attainment D₀ B₀ hf hb hμ hN
  refine ⟨W,⟨J,A,hv,hk,X,r,K,R₀,s₀,Z,C,G₀,P,hP,hW⟩,h,?_⟩
  filter_upwards [h.time,hl] with L ht hs
  refine ⟨ht.1,?_⟩
  simp [hs,Kind.m]

end Switching.Two.Paper
