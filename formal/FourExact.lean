module
public import MCSSStatementBase

public import FourSaw
public import FourTwo
public import Switching

@[expose] public section

/-! The exact switch budget for the original four independent signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

theorem D_pos (hn : 2 ≤ N) : 0 < D N := by
  unfold D
  split
  next he =>
    by_cases h : N=2
    · subst N; norm_num [effective_two]
    obtain ⟨n,h'⟩ := he
    exact effective_pos (by exact_mod_cast (by omega : 4 ≤ N))
  next => exact_mod_cast (by omega : 0 < N)

theorem exact_iff (N : ℕ) (T : ℝ) :
    (0:State) ∈ interior (reach T N) ↔ 2 ≤ N ∧ 1/D N < T := by
  constructor
  · intro hi
    have hn := at_least_two hi
    obtain ⟨z,hz,hr⟩ := interior_axis hi
    refine ⟨hn,?_⟩
    by_cases h : N=2
    · subst N
      simpa [D,show Even 2 by decide,effective_two] using two_negative hz hr
    rw [div_lt_iff₀ (D_pos hn),mul_comm,D]
    split
    next he =>
      have hm := he
      obtain ⟨n,h'⟩ := hm
      exact even_negative (by omega) he hz hr
    next => exact negative_requires_many hz hr
  rintro ⟨hn,ht⟩
  by_cases h : N=2
  · subst N
    apply two_suffices
    simpa [D,show Even 2 by decide,effective_two] using ht
  by_cases he : Even N
  · rw [D,ite_eq_left he] at ht
    have hm := he
    obtain ⟨n,h'⟩ := hm
    exact even_suffices (by omega) he ht
  rw [div_lt_iff₀ (D_pos hn),mul_comm,D,ite_eq_right he] at ht
  exact (odd_exact (by omega) (Nat.not_even_iff_odd.mp he)).mpr ht

theorem budget_test (hT : 0 < T) (N : ℕ) :
    (0:State) ∈ interior (reach T N) ↔ 2 ≤ N ∧ 1/T < D N := by
  rw [exact_iff]
  by_cases hn : 2 ≤ N
  · rw [div_lt_iff₀ (D_pos hn),div_lt_iff₀ hT,mul_comm T]
  simp [hn]

def minimum (T : ℝ) := sInf {n : ℕ | (0:State) ∈ interior (reach T n)}

theorem exact_minimum (hT : 0 < T) :
    IsLeast {n : ℕ | 2 ≤ n ∧ 1/T < D n} (minimum T) ∧
    (0:State) ∈ interior (reach T (minimum T)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/T)
  have ht : 1 < (count m:ℝ)*T := by
    apply (div_lt_iff₀ hT).mp
    unfold count
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hi : (0:State) ∈ interior (reach T (minimum T)) :=
    Nat.sInf_mem (s := {n : ℕ | (0:State) ∈ interior (reach T n)}) ⟨_,odd_suffices m ht⟩
  exact ⟨⟨(budget_test hT _).mp hi, fun n hn =>
    Nat.sInf_le (s := {i : ℕ | (0:State) ∈ interior (reach T i)}) ((budget_test hT n).mpr hn)⟩,hi⟩

#print axioms exact_iff
#print axioms exact_minimum

end Switching.Four
