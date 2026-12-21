module
public import MCSSStatementBase

public import LowCardinality
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-! The capacity in Proposition C.1 can count distinct germs even when arbitrary extensions differ away from the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {T : ℝ}



omit [NormedSpace ℝ E] in
lemma germ_representatives (V : Fields ι E) :
    ∃ ρ : range (germs V) → ι, ∀ i, V i =ᶠ[𝓝 0] V (ρ (rangeFactorization (germs V) i)) := by
  let hπ := rangeFactorization_surjective (f := germs V)
  refine ⟨Function.surjInv hπ,fun i => Germ.coe_eq.mp ?_⟩
  exact congrArg Subtype.val (Function.surjInv_eq hπ (rangeFactorization (germs V) i)).symm

theorem C1_germs [Finite ι] [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (hV : Regular V) (h : STLC V) : Covers V (max 5 (range (germs V)).ncard) := by
  classical
  let G := germs V
  let _ := (finite_range G).fintype
  obtain ⟨ρ,he⟩ := germ_representatives V
  let W : Fields (range G) E := fun j => V (ρ j)
  have hw : Regular W := fun j => hV (ρ j)
  have hs : STLC W := h.relabel hV (rangeFactorization G) he
  have hc : Covers W (max 5 (Fintype.card (range G))) := proposition_C1 hn W hw hs
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact hc.relabel hw ρ fun _ => .rfl

theorem C1_germ_lists [Finite ι] [DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E]
    (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (hV : Regular V) (h : Punctured V) (ht : 0 < T) :
    ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∃ w : List (ι × ℝ), w ≠ [] ∧
      w.length ≤ max 5 (range (germs V)).ncard ∧
      Physical.changes w ≤ max 5 (range (germs V)).ncard - 1 ∧
      (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧
      Physical.duration w < T ∧ Path V w 0 x := by
  obtain ⟨r,hr,hh⟩ := (C1_germs hn hV (h.nonempty_words hV)).list_ball ht
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨w,hne,hl,hp,hw,ha⟩ := hh x hx
  have he := Physical.changes_le _ hne
  exact ⟨w,hne,hl,by omega,ha.positive,hp,hw,ha⟩

end Switching.Low
