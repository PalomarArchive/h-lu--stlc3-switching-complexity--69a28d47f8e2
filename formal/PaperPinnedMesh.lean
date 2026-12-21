module
public import MCSSStatementBase

public import PaperPinnedArc

@[expose] public section

/-! Join the two zero-error arcs with one positive fall and take the
two integral limits on the same family of words. -/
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

def PinnedPlan (J : Shape F k) (P C : ℝ) (g : ℝ → ℝ → ℝ) (ψ X f : ℝ → ℝ)
    (N : ℝ → ℕ) (s₀ : ℝ → ℝ) (Z : ℝ → Partition)
    (L : ℝ) (W : Tour F .interval X L (s₀ L) (Z L)) : Prop :=
  ∃ (h : (Z L).Valid f (s₀ L/L) (N L) C)
    (l : PinnedArc J g ψ X P L 0 (Z L).n (Z L).l)
    (r : PinnedArc J g ψ X P L L (Z L).p (Z L).r),
    W.left = l.chain h.left ∧ W.right = r.chain h.right

theorem Mesh.pinned (B₀ : Mesh X ψ f N s₀ Z C) (R₀ : Reference X g ψ c ν r K)
    (N₀ : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    {J : Shape (centered M ψ) k} (A : Jet J) (hv : J.v = drift g ψ)
    (hf : Density f) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .interval)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ P : ℝ, 0 < P ∧ Routes (centered M ψ) .interval k A.β (6*A.K .interval) X s₀ Z
      (PinnedPlan J P C g ψ X f N s₀ Z) := by
  obtain ⟨P,hP,hp⟩ := B₀.sized R₀ D₀ hf hμ hN
  obtain ⟨r',hr,hg⟩ := N₀.fall D₀
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [R₀.arc D₀,small_lt hr,B₀.grids,hp,
      PinnedArc.exists_arc (f := f) N₀ D₀ J P R₀ hv] with L ha hl h₀ h₁ he
    obtain ⟨hs,hZ⟩ := h₀
    obtain ⟨l⟩ := he hZ.left (Or.inl rfl) h₁.1
    obtain ⟨r⟩ := he hZ.right (Or.inr rfl) h₁.2
    obtain ⟨p⟩ := hg.middle hl.le ha hs
    exact ⟨⟨l.chain hZ.left,p,r.chain hZ.right⟩,hZ,l,r,rfl,rfl⟩
  intro ε he
  filter_upwards [PinnedArc.fits (f := f) A P R₀ D₀ hv he] with L h₀ W hw
  obtain ⟨hZ,l,r,hl,hr⟩ := hw
  rw [Tour.Fits,hl,hr]
  exact ⟨h₀ hZ.left (Or.inl rfl) l,h₀ hZ.right (Or.inr rfl) r⟩

def PinnedSample (G : Pair) (g : ℝ → ℝ → ℝ) (ψ f : ℝ → ℝ) (N : ℝ → ℕ)
    (k : ℕ) (c ν : ℝ) (W : ℝ → Trip (scalar G) Kind.interval.allows 0 0) : Prop :=
  ∃ (J : Shape G k), J.v = drift g ψ ∧
    ∃ X r K, ∃ R₀ : Reference X g ψ c ν r K, ∃ s₀ Z C, Mesh X ψ f N s₀ Z C ∧
      ∃ P : ℝ, 0 < P ∧ Selected R₀.zero (PinnedPlan J P C g ψ X f N s₀ Z) W

theorem Normal.pinned_attainment (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    {b₀ : ℝ≥0} (hf : Density f) (hb : LipschitzOnWith b₀ f (Icc 0 1))
    (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .interval)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ W : ℝ → Trip (scalar (centered M ψ)) Kind.interval.allows 0 0,
      PinnedSample (centered M ψ) g ψ f N k c ν W ∧
      Measured (i := .interval) k β
        (6*(β*(2*c*ν*ν₁)^2/720)/μ^4 * expense ν .interval f) ν N W ∧
      ∀ᶠ L in 𝓝[>] 0, (W L).len = N L + 1 := by
  obtain ⟨J,A,hv,_,_,_,hβ,_,_,hk⟩ := N₀.parameters_with_drift D₀ B₀
  obtain ⟨X,r,K,R₀,s₀,Z,C,G₀,_⟩ := D₀.riemann hf hb hμ hN
  obtain ⟨P,hP,T⟩ := G₀.pinned R₀ N₀ D₀ A hv hf hμ hN
  obtain ⟨W,hW⟩ := T.select R₀.zero
  have hs := T.measured G₀ hW R₀ hf D₀.order hμ hN
  refine ⟨W,⟨J,hv,X,r,K,R₀,s₀,Z,C,G₀,P,hP,hW⟩,?_,hs.count⟩
  rw [Jet.K,hβ,hk] at hs
  exact hs

end Switching.Two.Paper
