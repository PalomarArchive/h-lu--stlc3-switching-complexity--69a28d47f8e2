module
public import MCSSStatementBase

public import PaperRoutes

@[expose] public section

/-! The literal construction with constant amplitudes in the interval:
one leg per cell, plus the central fall. -/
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


def BlendPlan (A : Jet J) (ν P C : ℝ) (X f : ℝ → ℝ)
    (N : ℝ → ℕ) (s₀ : ℝ → ℝ) (Z : ℝ → Partition)
    (L : ℝ) (W : Tour F .interval X L (s₀ L) (Z L)) : Prop :=
  ∃ (h : (Z L).Valid f (s₀ L/L) (N L) C)
    (l : BlendArc A ν P L 0 X f (N L) (Z L).n (Z L).l)
    (r : BlendArc A ν P L L X f (N L) (Z L).p (Z L).r),
    W.left = l.chain h.left ∧ W.right = r.chain h.right

theorem Mesh.blends (B₀ : Mesh X ψ f N s₀ Z C) (R₀ : Reference X g ψ c ν r K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (A : Jet J) (hv : J.v = drift g ψ)
    (hfall : ∃ r, 0 < r ∧ Fall F ψ r)
    (hf : Density f) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .interval)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ P : ℝ, 0 < P ∧ Routes F .interval k A.β (A.K .interval) X s₀ Z
      (BlendPlan A ν P C X f N s₀ Z) := by
  obtain ⟨P,hP,hp⟩ := B₀.sized R₀ D₀ hf hμ hN
  obtain ⟨r',hr,hg⟩ := hfall
  have hq : Tendsto (fun L : ℝ => C/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop B₀.counts
  have hn : ∀ᶠ L in 𝓝[>] 0, 0 < N L := by
    filter_upwards [B₀.counts.eventually (eventually_gt_atTop 0)] with L hL
    exact_mod_cast hL
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [R₀.arc D₀,small_lt hr,B₀.grids,hp,hn,
      hq.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      BlendArc.exists_arc (X := X) A ν P hf] with L ha hl h₀ h₁ h₂ h₃ he
    obtain ⟨hs,hZ⟩ := h₀
    obtain ⟨l⟩ := he hZ.left hZ.regL ha (Or.inl rfl) h₂ h₃ h₁.1
    obtain ⟨r⟩ := he hZ.right hZ.regR ha (Or.inr rfl) h₂ h₃ h₁.2
    obtain ⟨p⟩ := hg.middle hl.le ha hs
    exact ⟨⟨l.chain hZ.left,p,r.chain hZ.right⟩,hZ,l,r,rfl,rfl⟩
  intro ε he
  obtain ⟨δ,hδ,hfit⟩ := BlendArc.fits A P R₀ D₀ hv hf he
  filter_upwards [hfit,hn,hq.eventually (ge_mem_nhds hδ)] with L h₀ h₁ h₂ W hw
  obtain ⟨hZ,l,r,hl,hr⟩ := hw
  rw [Tour.Fits,hl,hr]
  exact ⟨h₀ hZ.left hZ.regL (Or.inl rfl) h₁ h₂ l,
    h₀ hZ.right hZ.regR (Or.inr rfl) h₁ h₂ r⟩


theorem Normal.blend_attainment (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    {b₀ : ℝ≥0} (hf : Density f) (hb : LipschitzOnWith b₀ f (Icc 0 1))
    (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .interval)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ (J : Shape (centered M ψ) k) (A : Jet J),
      J.v = drift g ψ ∧ A.k₂ = 2*c*ν*ν₁ ∧
      ∃ X r K, ∃ R₀ : Reference X g ψ c ν r K, ∃ s₀ Z C, Mesh X ψ f N s₀ Z C ∧
      ∃ P : ℝ, 0 < P ∧ ∃ W : ℝ → Trip (scalar (centered M ψ)) Kind.interval.allows 0 0,
        Selected R₀.zero (BlendPlan A ν P C X f N s₀ Z) W ∧
        Measured (i := .interval) k β
          (β*(2*c*ν*ν₁)^2/720/μ^4 * expense ν .interval f) ν N W ∧
        ∀ᶠ L in 𝓝[>] 0, (W L).len = N L + 1 := by
  obtain ⟨J,A,hv,_,_,_,hβ,_,_,hk⟩ := N₀.parameters_with_drift D₀ B₀
  obtain ⟨X,r,K,R₀,s₀,Z,C,G₀,_⟩ := D₀.riemann hf hb hμ hN
  obtain ⟨P,hP,T⟩ := G₀.blends R₀ D₀ A hv (N₀.fall D₀) hf hμ hN
  obtain ⟨W,hW⟩ := T.select R₀.zero
  have hs := T.measured G₀ hW R₀ hf D₀.order hμ hN
  refine ⟨J,A,hv,hk,X,r,K,R₀,s₀,Z,C,G₀,P,hP,W,hW,?_,hs.count⟩
  rw [Jet.K,hβ,hk] at hs
  exact hs

end Switching.Two.Paper
