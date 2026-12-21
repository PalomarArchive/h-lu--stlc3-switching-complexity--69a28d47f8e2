module
public import MCSSStatementBase

public import PaperEndArc

@[expose] public section

/-! The literal two-arc construction for endpoint controls before
merging adjacent falls. -/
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

variable {r₀ : ℝ}

def EndPlan (F : Pair) (X ψ f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (r C : ℝ)
    (N : ℝ → ℕ) (s₀ : ℝ → ℝ) (Z : ℝ → Partition)
    (L : ℝ) (W : Tour F .ends X L (s₀ L) (Z L)) : Prop :=
  ∃ (h : (Z L).Valid f (s₀ L/L) (N L) C)
    (l : EndArc F X ψ g r L 0 (Z L).n (Z L).l)
    (a : EndArc F X ψ g r L L (Z L).p (Z L).r),
    W.left = l.chain h.left ∧ W.right = a.chain h.right

theorem Mesh.endpoints (B₀ : Mesh X ψ f N s₀ Z C) (R₀ : Reference X g ψ c ν r₀ K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (J : Shape F k)
    (hfall : ∃ r, 0 < r ∧ Fall F ψ r) (hp : Horizontal (shadow F) g ψ)
    (hRate : ∃ B r, RateBounds g (2*c*ν) B r)
    (hf : Density f) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .ends)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ r : ℝ, 0 < r ∧ Routes F .ends k β (β*(2*c*(1-ν))^2/12) X s₀ Z
      (EndPlan F X ψ f g r C N s₀ Z) := by
  obtain ⟨P,_,hp'⟩ := B₀.sized R₀ D₀ hf hμ hN
  obtain ⟨B,r,hB⟩ := hRate
  obtain ⟨D,R,hD⟩ := D₀.curve_bounds
  refine ⟨r,hB.radius,?_,?_⟩
  · have he := EndArc.exists_arc (f := f) J R₀ D₀ hD hB hfall hp
    obtain ⟨r',hr,hg⟩ := hfall
    filter_upwards [R₀.arc D₀,small_lt hr,B₀.grids,he] with L ha hl h₀ h₁
    obtain ⟨hs,hZ⟩ := h₀
    obtain ⟨l⟩ := h₁ hZ.left (Or.inl rfl)
    obtain ⟨a⟩ := h₁ hZ.right (Or.inr rfl)
    obtain ⟨p⟩ := hg.middle hl.le ha hs
    exact ⟨⟨l.chain hZ.left,p,a.chain hZ.right⟩,hZ,l,a,rfl,rfl⟩
  intro ε he
  filter_upwards [EndArc.fits (f := f) F P R₀ D₀ hD hB he,hp'] with L h₀ h₁ W hw
  obtain ⟨hZ,l,a,hl,ha⟩ := hw
  rw [Tour.Fits,hl,ha]
  exact ⟨h₀ hZ.left (Or.inl rfl) h₁.1 l,h₀ hZ.right (Or.inr rfl) h₁.2 a⟩

theorem Normal.endpoint_sampling (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    {b₀ : ℝ≥0} (hf : Density f) (hb : LipschitzOnWith b₀ f (Icc 0 1))
    (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k .ends)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ X r₀ K, ∃ R₀ : Reference X g ψ c ν r₀ K, ∃ s₀ Z C, Mesh X ψ f N s₀ Z C ∧
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℝ → Trip (scalar (centered M ψ)) Kind.ends.allows 0 0,
      Selected R₀.zero (EndPlan (centered M ψ) X ψ f g r C N s₀ Z) W ∧
      Measured (i := .ends) k β
        (β*(2*c*(1-ν))^2/12/μ^2 * expense ν .ends f) ν N W := by
  obtain ⟨J,_⟩ := N₀.shape D₀ B₀
  obtain ⟨X,r₀,K,R₀,s₀,Z,C,G₀,_⟩ := D₀.riemann hf hb hμ hN
  obtain ⟨r,hr,T⟩ := G₀.endpoints R₀ D₀ J (N₀.fall D₀)
    (N₀.horizontal_legs D₀).1 (N₀.rate_bounds D₀) hf hμ hN
  obtain ⟨W,hW⟩ := T.select R₀.zero
  exact ⟨X,r₀,K,R₀,s₀,Z,C,G₀,r,hr,W,hW,T.measured G₀ hW R₀ hf D₀.order hμ hN⟩

end Switching.Two.Paper
