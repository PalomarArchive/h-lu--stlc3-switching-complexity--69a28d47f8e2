module
public import MCSSStatementBase

public import SwitchLower
public import SwitchUpper

@[expose] public section

/-!
The counterexample uses Bool × Bool (four fixed modes) and ℝ × ℝ × ℝ.
The central theorem quantifies over the actual ODE solution chains.
-/
set_option autoImplicit false
namespace Switching
open Set

theorem stlc : STLC := by
  intro T hT
  obtain ⟨m,hm⟩ := exists_nat_gt (1/T)
  have hlt : 1 < (count m : ℝ)*T := by
    apply (div_lt_iff₀ hT).mp
    unfold count
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact interior_mono (subset_iUnion (reach T) (count m)) (odd_suffices m hlt)

theorem odd_exact {N : ℕ} (hn : 3 ≤ N) (ho : Odd N) {T : ℝ} :
    (0 : State) ∈ interior (reach T N) ↔ 1 < (N:ℝ)*T := by
  constructor
  · exact interior_requires_many
  · obtain ⟨k,rfl⟩ := odd_iff_exists_bit1.mp ho
    have he : 2*k+1 = count (k-1) := by unfold count; omega
    rw [he]
    exact odd_suffices _

/-- Quantitative upper and lower witnesses, so the minimum is 1/T + O(1). -/
theorem matching {T : ℝ} (ht : 0 < T) (ht' : T ≤ 1) :
    (∀ N : ℕ, (0 : State) ∈ interior (reach T N) → 1/T < (N:ℝ)) ∧
    (∃ N : ℕ, (N:ℝ) ≤ 1/T+2 ∧ (0 : State) ∈ interior (reach T N)) := by
  constructor
  · exact fun _ hi => (div_lt_iff₀ ht).mpr (interior_requires_many hi)
  · let x := (1/T-1)/2
    have hx : 0 ≤ x := by
      have hi : 1 ≤ 1/T := (le_div_iff₀ ht).mpr (by linarith)
      unfold x
      linarith
    let m := ⌊x⌋₊
    have h1 : (m:ℝ) ≤ x := Nat.floor_le hx
    have h2 : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
    unfold x at h1 h2
    refine ⟨count m, ?_, odd_suffices m ((div_lt_iff₀ ht).mp ?_)⟩
    · unfold count
      push_cast
      linarith
    · unfold count
      push_cast
      linarith

theorem counterexample :
    Fintype.card Mode = 4 ∧
    (∀ m : Mode, ∀ p : State, AnalyticAt ℝ (field m) p) ∧
    STLC ∧ ¬ UniformBound :=
  ⟨by decide, analytic_field, stlc, no_uniform_bound⟩

#print axioms counterexample
#print axioms matching
#print axioms odd_exact
#print axioms negative_requires_many
#print axioms arc_iff

end Switching
