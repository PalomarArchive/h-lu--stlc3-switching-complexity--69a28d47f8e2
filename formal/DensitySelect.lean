module
public import MCSSStatementBase

public import DensityWord

@[expose] public section

/-! One choice of a word for every sufficiently small reference
length. Approximation of an infimum needs no maximizing trajectory,
or compactness with respect to the integer budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

structure Saturates (A : Jet J) (i : Kind) (N₀ : ℝ → ℕ) (μ : ℝ)
    (W : ℝ → AxisWord F i) : Prop where
  positive : 0 < μ
  gain : 0 < A.gain i μ
  feasible : ∀ᶠ L in 𝓝[>] 0, (W L).Feasible k μ L (N₀ L)
  lower : ∀ x < A.gain i μ, ∀ᶠ L in 𝓝[>] 0, x < (W L).depth k L

theorem Jet.select (A : Jet J) (i : Kind) (hμ : 0 < μ) (hN : BudgetFloor N₀ k i μ)
    (hg : 0 < A.gain i μ) : ∃ W : ℝ → AxisWord F i, Saturates A i N₀ μ W := by
  let cost := fun (L : ℝ) (w : AxisWord F i) => max 0 (A.gain i μ-w.depth k L)
  let S := fun L => {x : ℝ | ∃ w : AxisWord F i, w.Feasible k μ L (N₀ L) ∧ x = cost L w}
  have hl (L : ℝ) : BddBelow (S L) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,_,rfl⟩
    exact le_max_left _ _
  have chooseW (L : ℝ) : ∃ w : AxisWord F i, (S L).Nonempty → 0 < L →
      w.Feasible k μ L (N₀ L) ∧ cost L w < sInf (S L)+L := by
    by_cases h : (S L).Nonempty ∧ 0 < L
    · obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt h.1 (lt_add_of_pos_right _ h.2)
      exact ⟨w,fun _ _ => ⟨hw,he⟩⟩
    · exact ⟨⟨0,.nil 0⟩,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose W hW using chooseW
  refine ⟨W,hμ,hg,?_,?_⟩
  · filter_upwards [small_pos,A.candidate i hμ hN (half_pos hg) (half_lt_self hg)] with L hL hh
    obtain ⟨w,hw,_⟩ := hh
    exact (hW L ⟨_,w,hw,rfl⟩ hL).1
  intro x hx
  obtain ⟨r,h₁,h₂⟩ := exists_between (max_lt hg hx)
  obtain ⟨hp,hr⟩ := max_lt_iff.mp h₁
  filter_upwards [small_pos,small_lt (sub_pos.mpr hr),A.candidate i hμ hN hp h₂]
    with L hL ht hh
  obtain ⟨w,hw,hz⟩ := hh
  have h₃ : cost L w ∈ S L := ⟨w,hw,rfl⟩
  have h₄ := (hW L ⟨_,h₃⟩ hL).2
  have h₅ : cost L w ≤ A.gain i μ-r :=
    max_le (sub_nonneg.mpr h₂.le) (sub_le_sub_left hz.le _)
  have h₆ : A.gain i μ-(W L).depth k L ≤ cost L (W L) := le_max_right _ _
  linarith only [h₄,h₅,h₆,csInf_le (hl L) h₃,ht]

end Switching.Two
