module
public import MCSSStatementBase

public import FourSame
public import FourGroupTent
public import FourInequality

@[expose] public section

/-! The even-budget objective, obtained directly from the durations.
All strict alternatives exclude equality. The remaining branch yields
a necessary shape for *every* maximizing word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

theorem ratio_from_price (ha : 0 < a) (ht : 0 < t)
    (hu : t^3/a^2 ≤ U) (hv : V ≤ t^5) :
    V ≤ (a*t)^2*U ∧ (V = (a*t)^2*U ↔ V = t^5 ∧ t^3/a^2 = U) := by
  have h₁ := (div_le_iff₀ (sq_pos_of_pos ha)).mp hu
  have h₂ : t^5 ≤ (a*t)^2*U := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]
  refine ⟨hv.trans h₂,?_⟩
  rw [div_eq_iff (by positivity)]
  constructor
  · intro he
    refine ⟨hv.antisymm (h₂.trans_eq he.symm),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    linarith only [le_antisymm h₂ (he.symm.trans_le hv)]
  rintro ⟨e₁,e₂⟩
  linarith only [e₁,congrArg (t^2*·) e₂]

theorem strict_ratio (ha : 0 < a) (ht : 0 < t) (hb : a < b)
    (hu : t^3/a^2 ≤ U) (hv : V ≤ t^5) : V < (b*t)^2*U := by
  have hp : 0 < U := lt_of_lt_of_le (by positivity) hu
  exact (ratio_from_price ha ht hu hv).1.trans_lt
    (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hb ht) (by positivity) (by decide)) hp)

def Shape (N : ℕ) (w : Word) : Prop :=
  ∃ (d : Piece) (v : Word), w = d::v ∧ v.length = N ∧ d.1.2 ≠ (last d v).1.2 ∧
    High d v 0 ∧ (tally d v 0).template N (duration w)

theorem even_cases (hn : 4 ≤ N) (he : Even N) (hw : Positive w) (hne : w ≠ [])
    (hl : w.length ≤ N+1) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 < (effective N*duration w)^2*cost w 0 ∨ Shape N w := by
  have ht := duration_pos hw hne
  have hg := gain_le hw hy
  have hn' : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have hs := strict hn'
  by_cases hs₀ : w.length ≤ N
  · have hu := (length_lower hw hne hx (N := N-1) (by omega)).2
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hu
    exact Or.inl (strict_ratio (by linarith) ht (by linarith) hu hg)
  cases w with
  | nil => contradiction
  | cons d w =>
    have hl' : w.length = N := by rw [List.length_cons] at hl hs₀; omega
    by_cases hh : High d w 0
    · by_cases hy' : d.1.2 = (last d w).1.2
      · have hv : w ≠ [] := by intro h; simp [h] at hl'; omega
        obtain ⟨v,e,rfl⟩ : ∃ v e, w = v++[e] := ⟨_,_,(List.dropLast_append_getLast hv).symm⟩
        rw [last_append] at hy'
        have hu := (same hw hy' hx hy).2.2.2.2
        rw [List.length_append,List.length_singleton] at hl'
        rw [show (v.length:ℝ)+1 = N by exact_mod_cast hl'] at hu
        exact Or.inl (hu.trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by linarith) ht.le)
            (mul_le_mul_of_nonneg_right hs.le ht.le) 2) (cost_nonneg hw 0)))
      obtain ⟨hu,_,hshape⟩ := grouped (hl'.symm ▸ he) hy' hh hx hy
      rw [hl'] at hu hshape
      obtain ⟨hb,hee⟩ := ratio_from_price (effective_pos hn') ht hu hg
      rcases hb.eq_or_lt with hb|hb
      · obtain ⟨_,hc⟩ := hee.mp hb
        exact Or.inr ⟨d,w,rfl,hl',hy',hh,hshape hc⟩
      exact Or.inl hb
    have hu := failed_price hw hx hh (by omega)
    rw [hl'] at hu
    exact Or.inl (strict_ratio (by linarith) ht (by linarith) hu hg)

theorem Shape.saturates (h : Shape N w) (hn : 4 ≤ N) (he : Even N)
    (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 = (effective N*duration w)^2*cost w 0 := by
  obtain ⟨d,w,rfl,rfl,hs,hh,ht⟩ := h
  obtain ⟨hv,hc⟩ := realizes he hs hh hx hy ht
  have hp := effective_pos (show 4 ≤ (w.length:ℝ) by exact_mod_cast hn)
  rw [hv,← hc]
  field_simp

theorem even_bound (hn : 4 ≤ N) (he : Even N) (hw : Positive w) (hne : w ≠ [])
    (hl : w.length ≤ N+1) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 ∧
      (gain w 0 = (D N*duration w)^2*cost w 0 ↔ Shape N w) := by
  rw [D,ite_eq_left he]
  rcases even_cases hn he hw hne hl hx hy with hh|hs
  · exact ⟨hh.le,fun h => False.elim (hh.ne h),fun h => h.saturates hn he hx hy⟩
  exact ⟨(hs.saturates hn he hx hy).le,fun _ => hs,fun h => h.saturates hn he hx hy⟩

end Groups

end Switching.Four
