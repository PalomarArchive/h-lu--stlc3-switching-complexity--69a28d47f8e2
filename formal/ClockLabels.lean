module
public import MCSSStatementBase

public import ReducedMoments
public import PhysicalCounter

@[expose] public section

/-! The physical and normalized words induce identical counts,
including the active count after suppressing repeated cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric Physical Paper
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ} {i : Kind}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {ι : Type} {V : ι → State → State}

lemma prepend_labels (u t s : ℝ) {w v : Table} (h : w.map Prod.fst = v.map Prod.fst) :
    (prepend u t w).map Prod.fst = (prepend u s v).map Prod.fst ∧ jump u w = jump u v := by
  cases w <;> cases v <;> simp only [List.map_nil,List.map_cons,List.cons.injEq] at h
  · exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  rename_i x l y r
  obtain ⟨a,b⟩ := x
  obtain ⟨a',b'⟩ := y
  change a = a' ∧ _ at h
  obtain ⟨rfl,he⟩ := h
  by_cases hu : u = a <;> simp [prepend,hu,he,jump]

lemma counts_by_label {w v : Table} (h : w.map Prod.fst = v.map Prod.fst) :
    (pack w).map Prod.fst = (pack v).map Prod.fst ∧
      changes w = changes v ∧ live w = live v := by
  induction w generalizing v with
  | nil =>
    have hv : v = [] := List.map_eq_nil_iff.mp h.symm
    subst v
    exact ⟨rfl,rfl,rfl⟩
  | cons x w ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      obtain ⟨a,b⟩ := x
      obtain ⟨a',b'⟩ := y
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨rfl,he⟩ := h
      obtain ⟨hp,hc,hl⟩ := ih he
      rw [pack,pack,changes_cons,changes_cons,live,live,(prepend_labels a b b' he).2,hc,hl]
      exact ⟨(prepend_labels a b b' hp).1,rfl,rfl⟩

theorem change_clock {w v : Table} (h : w.map Prod.fst = v.map Prod.fst) :
    changes w = changes v ∧ q w = q v :=
  ⟨(counts_by_label h).2.1,(counts_by_label (counts_by_label h).1).2.2⟩

end Switching.Two.Reduction
