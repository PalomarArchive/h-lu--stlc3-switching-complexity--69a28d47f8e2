module
public import MCSSStatementBase

public import PaperTubeClosing
public import PaperSimpleBudget

@[expose] public section

/-! Ball recovery at L=T/4 without the optimal displacement or
the optimal density. The integer budget includes the closing pieces. -/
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

def SimpleLaw (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  Data g H ψ k c ν ν₁ β d ∧
  ∀ i : Kind, let μ := simpleRate k c ν ν₁ β d i
              let N := blocks k i μ
              let E := simplePrice c ν ν₁ β i/μ^i.power
              ∃ W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0,
                Simple (centered M ψ) g ψ N k c ν ν₁ i W ∧
                ∃ V U B K, Realization F (centered M ψ) i k ν β d E N W V U B K ∧
                  ∀ᶠ T in 𝓝[>] 0, Prefix (U (T/4)) T (simpleCount k i μ T)
                    (simpleRadius k ν d*T^(2*k+1))

theorem Normal.simple_law (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j, AnalyticAt ℝ (F j) 0) (hξ : SectionLaw ξ) :
    SimpleLaw F M g H ψ k c ν ν₁ β d := by
  refine ⟨D₀,?_⟩
  intro i μ N E
  obtain ⟨hμ,h₀⟩ := D₀.simple_gain i
  obtain ⟨W,hw,hm,hc⟩ := N₀.simple D₀ B₀ i hμ (block_limit D₀.order i hμ)
  obtain ⟨J,_⟩ := N₀.shape D₀ B₀
  have hβ := D₀.signs.2.2.2.1
  have hK := (N₀.relative D₀).key J hβ D₀.signs.2.2.2.2
  obtain ⟨V,U,B,K,h⟩ := hm.realize hc J hβ hK (N₀.returning D₀ ha hξ i)
  have hp := mul_pos D₀.signs.2.2.2.2 (Bstar_pos D₀.signs.2.1.1 k)
  have hr : 0 < d*Bstar ν k/4 := div_pos hp (by norm_num)
  have h₁ := h.fill hξ (Blowup.close N₀ D₀) D₀.order hr
    (by linarith only [h₀,hp]) (by norm_num : (0:ℝ) < 2)
  refine ⟨W,hw,V,U,B,K,h,?_⟩
  filter_upwards [small_pos,small_uniform h₁ 1] with T hT hf
  have h₂ := hf (T/4) (by positivity) (by linarith) T (simpleCount k i μ T)
    (by linarith) (simpleCount_eq k i μ T).ge
  rw [div_pow,← mul_div_assoc, mul_div_right_comm] at h₂
  exact h₂

theorem SimpleLaw.cover (h : SimpleLaw F M g H ψ k c ν ν₁ β d) (i : Kind) :
    ∀ᶠ T in 𝓝[>] 0, euclidean (simpleRadius k ν d*T^(2*k+1)) ⊆
      reach F i.allows T (simpleCount k i (simpleRate k c ν ν₁ β d i) T) := by
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := h.2 i
  exact hh.mono fun _ hp => hp.ball

theorem SimpleLaw.sufficient (h : SimpleLaw F M g H ψ k c ν ν₁ β d)
    (i : Kind) : Sufficient F k i := by
  let μ := simpleRate k c ν ν₁ β d i
  have hμ : 0 < μ := (h.1.simple_gain i).1
  have hm := i.mpos
  let D := i.m*μ*4^(gamma k i)+1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨simpleRadius k ν d,D^i.power,h.1.simple_radius,pow_pos hd _,?_⟩
  have ht := (simpleCount_limit h.1.order i hμ).eventually_lt_const (lt_add_one _)
  filter_upwards [small_pos,ht,h.cover i] with T hT h₀ h₁
  refine ⟨simpleCount k i μ T,?_,h₁⟩
  rw [← gamma_power _ _ hT]
  exact pow_le_pow_left₀ (by positivity) h₀.le _

end Switching.Two.Paper
