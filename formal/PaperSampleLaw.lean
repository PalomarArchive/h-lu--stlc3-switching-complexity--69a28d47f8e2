module
public import MCSSStatementBase

public import PaperTubeClosing
public import PaperRecovery

@[expose] public section

/-! Sharp recovery via the two nonuniform mesh constructions.
The obstruction uses the analytic paper coordinates. -/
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
variable {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def Lower (F : Pair) (k : ℕ) (i : Kind) (R C : ℝ) : Prop :=
  ∀ {x y a : ℝ}, C < x → x < y → 0 < a → a < radiusProfile R C i.power x →
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^(gamma k i) →
      euclidean (a*T^(2*k+1)) ⊆ reach F i.allows T N

theorem Recovery.lower (p : Recovery F M g H ψ k c ν ν₁ β d) (i : Kind) :
    Lower F k i (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) := by
  intro x y a hx hy ha ha'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu⟩ := p.2 i x y a hx hy ha ha'
  exact hu.mono fun _ h q hq => (h q hq).ball

theorem Lower.sufficient (p : Lower F k i R C) (hk : 4 ≤ k) (hR : 0 < R) (hC : 0 < C) :
    Sufficient F k i := by
  let x := C+1
  let y := x+1
  have hx : C < x := lt_add_one _
  have hy : x < y := lt_add_one _
  have hy' := hC.trans (hx.trans hy)
  obtain ⟨a,ha,ha'⟩ := exists_between (profile_positive hR hC (kind_pos i) hx)
  refine ⟨a,(y+1)^i.power,ha,by positivity,?_⟩
  filter_upwards [small_pos,p hx hy ha ha',(small_gamma hk i).eventually_lt_const one_pos]
    with T hT hu ht
  obtain ⟨h₀,h₁⟩ := block_bounds k i hy' hT
  refine ⟨blocks k i y T,?_,hu _ h₀⟩
  rw [← gamma_power _ _ hT]
  exact pow_le_pow_left₀ (hy'.le.trans h₀) (h₁.le.trans (add_le_add_right ht.le y)) _

theorem Normal.recovered (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j, AnalyticAt ℝ (F j) 0) (hξ : SectionLaw ξ) :
    Recovery F M g H ψ k c ν ν₁ β d :=
  (N₀.samples D₀ B₀ ha hξ).recovery (Blowup.close N₀ D₀) hξ

theorem Normal.sampled_sharp (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j, AnalyticAt ℝ (F j) 0) (hξ : SectionLaw ξ) :
    TableLaw F k c ν ν₁ β d := by
  obtain ⟨J,A₀,_,hv,_,hb,hd,h₁,h₂⟩ := N₀.parameters D₀ B₀
  obtain ⟨C₀,_⟩ := N₀.chart D₀ ha
  intro i
  have hp : A₀.K i = price c ν ν₁ β i := by
    cases i <;> simp only [price,unitPrice,Jet.K,hb,h₁,h₂]
  have hu := C₀.sharp_upper A₀ i
  simp only [Jet.depth,Jet.threshold,hv,hd,hp] at hu
  have hl : Lower F k i (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) :=
    (N₀.recovered D₀ B₀ ha hξ).lower i
  exact SharpBounds.law ⟨D₀.order,hl.sufficient D₀.order hu.1 hu.2.1,hu,hl⟩

end Switching.Two.Paper
