module
public import MCSSStatementBase

public import PaperReturn
public import PaperResults

@[expose] public section

/-! The density limits in analytic coordinates, including the affine
height correction f(η) on the original return section. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


theorem Normal.densities (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) (B : Bounds c ν ν₁ β d)
    (hf : ∀ j, AnalyticAt ℝ (F j) 0) (hc : SectionLaw ξ) :
    DensityLaw F (centered M ψ) k ν β d (price c ν ν₁ β .ends)
      (price c ν ν₁ β .interval) := by
  obtain ⟨J,A,_,hv,_,hb,hd,h₁,h₂⟩ := N.parameters D B
  intro i μ N₀ hμ hN f hf'
  have h : Relative (centered M ψ) k A.β A.d := by rw [hb,hd]; exact N.relative D
  have hp : unitPrice i (price c ν ν₁ β .ends) (price c ν ν₁ β .interval) = A.K i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hb,h₁,h₂]
  rw [hp]
  simpa only [hv,hb,hd] using
    (A.attain_lift h i hμ hN hf').transfer (N.returning D hf hc i)

theorem affine_section : SectionLaw back := by
  refine ⟨f,by unfold f; fun_prop,by norm_num [f],?_⟩
  have ht : Tendsto (fun q : Plane => ((0,q.1,q.2):State)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually back_change] with p hp
  obtain ⟨x,z⟩ := p
  simpa using hp

theorem quadratic_section : SectionLaw Quad.shift.back := by
  refine ⟨fun x => x^2,by fun_prop,by simp,?_⟩
  filter_upwards with p
  simp [Shear.back,Quad.shift,Quad.P]

theorem affine_densities :
    DensityLaw Affine.fields (centered modes Affine.Flow.ψ) 4 (2/3) (3/2) (369589791/1120)
      (1/8) (289/1080) := by
  have h := affine_normal.densities affine_data
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Affine.analytic j _) affine_section
  norm_num [price,unitPrice] at h ⊢
  exact h

theorem quadratic_densities :
    DensityLaw Quadratic.fields (centered Quad.modes Quadratic.S) 4 (1/2) 1 (7/16)
      (1/12) (1/46080) := by
  have h := quadratic_normal.densities quadratic_data
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Quadratic.analytic j _) quadratic_section
  norm_num [price,unitPrice] at h ⊢
  exact h

theorem family_densities (k : ℕ) (hk : 4 ≤ k) :
    DensityLaw (Family.fields k) (centered (Family.fields k) Poly.ψ) k (1/2) 1 1
      (1/12) (1/2880) := by
  have h := (family_normal k).densities (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Family.analytic k j _)
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun p => by simp⟩
  norm_num [price,unitPrice] at h ⊢
  exact h

end Switching.Two.Paper
