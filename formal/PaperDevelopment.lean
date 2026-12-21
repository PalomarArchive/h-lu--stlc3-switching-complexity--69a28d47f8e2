module
public import MCSSStatementBase

public import MomentAxis
public import PaperLocalBound
public import PaperPhysicalRecovery
public import PhysicalLaw

@[expose] public section

/-! The direct route through the analytic coordinates, limiting-curve
obstruction and nonuniform active-time grids of the manuscript. -/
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

structure Development (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  comparison : Key (centered M ψ) k β d
  physical : PhysicalRecovery F M g H ψ k c ν ν₁ β d
  bounds : ∀ i, SharpBounds F k i (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i)
  orders : Orders F k

theorem Development.table (h : Development F M g H ψ k c ν ν₁ β d) :
    TableLaw F k c ν ν₁ β d :=
  fun i => (h.bounds i).law

theorem Normal.development (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j q, AnalyticAt ℝ (F j) q) (hF : F false 0 ≠ F true 0)
    (hzero : act F 0 0 = 0) (hξ : SectionLaw ξ) :
    Development F M g H ψ k c ν ν₁ β d := by
  obtain ⟨J,A₀,_,hv,_,hb,hd,h₁,h₂⟩ := N₀.parameters D₀ B₀
  obtain ⟨C₀,_⟩ := N₀.chart D₀ (fun j => ha j 0)
  have hK := (N₀.relative D₀).key J D₀.signs.2.2.2.1 D₀.signs.2.2.2.2
  have hK' : Key (centered M ψ) k A₀.β A₀.d := by rwa [hb,hd]
  have hr := N₀.recovered D₀ B₀ (fun j => ha j 0) hξ
  have h (i : Kind) : SharpBounds F k i (Rstar ν d k)
      (Cstar ν d (price c ν ν₁ β i) k i) := by
    have hp : A₀.K i = price c ν ν₁ β i := by
      cases i <;> simp only [price,unitPrice,Jet.K,hb,h₁,h₂]
    have hu := C₀.sequence_upper_from A₀ hK' i (Selection.estimate N₀ D₀ A₀ i hb hp)
    simp only [Jet.depth,Jet.threshold,hv,hd,hp] at hu
    have hl : Lower F k i (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) := hr.lower i
    exact ⟨D₀.order,hl.sufficient D₀.order hu.1 hu.2.1,hu,hl⟩
  refine ⟨hK,hr.decode (fun j => contDiff_iff_contDiffAt.mpr fun q =>
    (ha j q).contDiffAt),h,?_⟩
  obtain ⟨lo,lo',be,bp,ne,np⟩ := C₀.lower ⟨J⟩
  have he := (h .ends).sufficient
  have hp := (h .interval).sufficient
  have he' := Two.orders D₀.order lo he
  have hp' := Two.orders D₀.order lo' hp
  rw [gamma_ends D₀.order] at he'
  rw [gamma_pc D₀.order] at hp'
  exact ⟨⟨ha,hF,hzero,he.stlc,hp.stlc,be,bp,ne,np⟩,he',hp',lo,lo',he,hp⟩

end Switching.Two.Paper
