module
public import MCSSStatementBase

public import FourCredit

@[expose] public section

/-! A junction that does not reverse x can be removed in x alone.
At an actual reversal with nonpositive signed amplitude, both adjacent
pieces contribute only one endpoint fee. Either case saves two fees. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

theorem parallel (hh : d.1.1 = e.1.1) (w : Word) (x : ℝ) :
    let f : Piece := (d.1,d.2+e.2)
    duration (d::e::w) = duration (f::w) ∧ X (d::e::w) x = X (f::w) x ∧
      cost (d::e::w) x = cost (f::w) x := by
  have he : x+sgn e.1.1*d.2+sgn e.1.1*e.2 = x+sgn e.1.1*(d.2+e.2) := by ring
  simp only [duration,cost,X,xCost,sx,hh,he]
  exact ⟨by ring,trivial,by ring⟩

theorem reversing (hh : d.1.1 ≠ e.1.1) (x : ℝ) :
    R d x = L e (x+sx d*d.2) := by
  unfold R L sx
  cases h : d.1.1 <;> cases g : e.1.1 <;> simp [h,g,sgn] at hh ⊢

theorem one_side (hw : 0 < d.2) (hr : R d x ≤ 0 ∨ L d x ≤ 0) :
    4*d.2^3 ≤ xCost d.1.1 x d.2 := by
  obtain ⟨ht,hc⟩ := totals d x
  have h : L d x * R d x ≤ 0 := by
    rcases hr with h|h
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [h,ht,hw]) h
    exact mul_nonpos_of_nonpos_of_nonneg h (by linarith only [h,ht,hw])
  rw [hc,← ht]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h (by linarith only [ht,hw] : 0 ≤ L d x+R d x)]

theorem failed (hu : 0 ≤ u) (hw : Positive (d::w)) (hn : ¬ High d w x) :
    3*u^2*duration (d::w) ≤ cost (d::w) x+
      (fee (L d x)+2*w.length+feeLast (X (d::w) x)-2)*u^3 := by
  have hp := pow_nonneg hu 3
  induction w generalizing d x with
  | nil => exact False.elim (hn trivial)
  | cons e w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    by_cases hh : d.1.1 = e.1.1
    · let f : Piece := (d.1,d.2+e.2)
      have hw' : Positive (f::w) :=
        positive_cons.mpr ⟨add_pos hd (positive_cons.mp hw).1,(positive_cons.mp hw).2⟩
      obtain ⟨ht,hx,hc⟩ := parallel hh w x
      rw [ht,hx,hc,List.length_cons,Nat.cast_add,Nat.cast_one,show L d x = L f x from rfl]
      linarith only [(credit hu hw' x).1]
    have h := step_cost d x hd hu
    have he := reversing hh x
    rw [High,← he] at hn
    by_cases hr : 0 < R d x
    · have h₂ := ih hw (fun p => hn ⟨hr,hr,p⟩)
      have h₃ := mul_le_mul_of_nonneg_right (fee_le (R d x)) hp
      simp only [duration,cost,X,List.length_cons,Nat.cast_add,Nat.cast_one,← he] at h₂ ⊢
      linarith only [h,h₂,h₃]
    have h₁ := (credit hu hw (x+sx d*d.2)).1
    have h₀ : fee (R d x) = 0 := ite_eq_right hr
    rw [h₀] at h
    simp only [duration,cost,X,List.length_cons,Nat.cast_add,Nat.cast_one,← he,h₀] at h₁ ⊢
    linarith only [h,h₁]

theorem optimize (ha : 0 < a) (ht : 0 ≤ t)
    (hl : ∀ u : ℝ, 0 ≤ u → 3*u^2*t ≤ U+2*a*u^3) :
    t^3/a^2 ≤ U := by
  have h : t^3/a^2 = 3*(t/a)^2*t-2*a*(t/a)^3 := by field_simp; ring
  rw [h]
  linarith only [hl (t/a) (div_nonneg ht ha.le)]

theorem failed_price (hw : Positive (d::w)) (hx : X (d::w) 0 = 0)
    (hn : ¬ High d w 0) (hl : 2 ≤ w.length) :
    duration (d::w)^3/((w.length:ℝ)-1)^2 ≤ cost (d::w) 0 := by
  have hh : 2 ≤ (w.length:ℝ) := by exact_mod_cast hl
  apply optimize (by linarith) (duration_nonneg hw)
  intro u hu
  have h := failed hu hw hn
  rw [hx,show feeLast 0 = 0 by simp [feeLast],show fee (L d 0) = 0 by simp [L,fee]] at h
  linarith only [h]

end Groups

end Switching.Four
