module
public import MCSSStatementBase

public import FourLedger

@[expose] public section

/-! A piece needs one unit of the cubic supporting-line penalty for
each end at which its outward signed coordinate is positive. A failed
turn saves at least one unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

def L (d : Piece) (x : ℝ) := -(sx d*x)
def R (d : Piece) (x : ℝ) := sx d*(x+sx d*d.2)
def fee (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem fee_le (x : ℝ) : fee x ≤ 1 := by unfold fee; split <;> norm_num
theorem fee_zero (hx : x = 0) : fee x = 0 := by simp [fee,hx]

theorem totals (d : Piece) (x : ℝ) :
    L d x + R d x = d.2 ∧
    xCost d.1.1 x d.2 = 4*(L d x ^ 3 + R d x ^ 3) := by
  unfold L R sx xCost
  cases d.1.1 <;> norm_num [sgn] <;> ring

theorem cubic_support (hx : 0 ≤ x) (hu : 0 ≤ u) :
    3*u^2*x ≤ 4*x^3+u^3 := by
  linarith only [mul_nonneg (sq_nonneg (2*x-u)) (add_nonneg hx hu)]

theorem cubic_end (hx : x ≤ 0) (h : 0 < x+y) (hu : 0 ≤ u) :
    3*u^2*(x+y) ≤ 4*(x^3+y^3)+(fee x+fee y)*u^3 := by
  have hy : 0 < y := by linarith
  rw [fee,ite_eq_right (not_lt.mpr hx),fee,ite_eq_left hy]
  linarith only [cubic_support h.le hu,mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hx hy.le) h.le]

theorem step_cost (d : Piece) (x : ℝ) (hh : 0 < d.2) (hu : 0 ≤ u) :
    3*u^2*d.2 ≤ xCost d.1.1 x d.2+(fee (L d x)+fee (R d x))*u^3 := by
  obtain ⟨h,h'⟩ := totals d x
  have hp := hh.trans_eq h.symm
  rw [h']
  calc
    _ = 3*u^2*(L d x+R d x) := by rw [h]
    _ ≤ _ := by
      rcases le_or_gt (L d x) 0 with ha|ha
      · exact cubic_end ha hp hu
      rcases le_or_gt (R d x) 0 with hb|hb
      · linarith only [cubic_end hb (by linarith only [hp] : 0 < R d x+L d x) hu]
      rw [fee,ite_eq_left ha,fee,ite_eq_left hb]
      linarith only [cubic_support ha.le hu,cubic_support hb.le hu]

def High : Piece → Word → ℝ → Prop
  | _, [], _ => True
  | d, e::w, x => 0 < R d x ∧ 0 < L e (x+sx d*d.2) ∧ High e w (x+sx d*d.2)

def feeLast (x : ℝ) : ℝ := if x = 0 then 0 else 1
theorem feeLast_le (x : ℝ) : feeLast x ≤ 1 := by unfold feeLast; split <;> norm_num

theorem credit (hu : 0 ≤ u) (hw : Positive (d::w)) (x : ℝ) :
    3*u^2*duration (d::w) ≤ cost (d::w) x+
      (fee (L d x)+2*w.length+feeLast (X (d::w) x))*u^3 ∧
    (¬ High d w x → 3*u^2*duration (d::w) ≤ cost (d::w) x+
      (fee (L d x)+2*w.length+feeLast (X (d::w) x)-1)*u^3) := by
  have hp := pow_nonneg hu 3
  induction w generalizing d x with
  | nil =>
    have h := step_cost d x (positive_cons.mp hw).1 hu
    have hb : fee (R d x) ≤ feeLast (x+sx d*d.2) := by
      unfold feeLast
      split
      · rename_i h0
        rw [R,h0,mul_zero,fee_zero rfl]
      exact fee_le _
    simp only [High,not_true_eq_false,false_implies,and_true,duration,cost,X,
      List.length_nil,Nat.cast_zero]
    linarith only [h,mul_le_mul_of_nonneg_right hb hp]
  | cons e w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    have h := step_cost d x hd hu
    obtain ⟨h1,h2⟩ := ih hw (x+sx d*d.2)
    have h3 := mul_le_mul_of_nonneg_right (fee_le (R d x)) hp
    have h4 := mul_le_mul_of_nonneg_right (fee_le (L e (x+sx d*d.2))) hp
    rw [High]
    simp only [duration,cost,X,List.length_cons,Nat.cast_add,Nat.cast_one] at h1 h2 ⊢
    constructor
    · linarith only [h,h1,h3,h4]
    intro hn
    by_cases ha : 0 < R d x
    · by_cases hb : 0 < L e (x+sx d*d.2)
      · linarith only [h,h2 (fun ht => hn ⟨ha,hb,ht⟩),h3,h4]
      have hx : fee (L e (x+sx d*d.2)) = 0 := ite_eq_right hb
      rw [hx] at h1
      linarith only [h,h1,h3]
    have hx : fee (R d x) = 0 := ite_eq_right ha
    rw [hx] at h
    linarith only [h,h1,h4]

theorem drop_end (hu : 0 ≤ u) (hw : Positive w) (hn : w ≠ [])
    (hx : x = 0 ∨ X w x = 0) :
    3*u^2*duration w ≤ cost w x + (2*w.length-1)*u^3 := by
  cases w with
  | nil => contradiction
  | cons d w =>
    have h := (credit hu hw x).1
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases hx with rfl|hx
    · rw [show fee (L d 0) = 0 by simp [L,fee]] at h
      linarith only [h,mul_le_mul_of_nonneg_right (feeLast_le (X (d::w) 0)) (pow_nonneg hu 3)]
    · rw [hx,show feeLast 0 = 0 by simp [feeLast]] at h
      linarith only [h,mul_le_mul_of_nonneg_right (fee_le (L d x)) (pow_nonneg hu 3)]

theorem omit_shorter (hw : Positive (d :: (w ++ [e])))
    (hx : X (d :: (w ++ [e])) 0 = 0) (hu : 0 ≤ u) :
    3*u^2*(duration (d :: (w ++ [e])) - min d.2 e.2) ≤
      cost (d :: (w ++ [e])) 0 + (2*((w.length:ℝ)+1)-1)*u^3 := by
  have hw' : Positive ((d::w)++[e]) := hw
  obtain ⟨hw1,hw2⟩ := positive_append.mp hw'
  obtain ⟨_,hw3⟩ := positive_cons.mp hw
  rcases le_total d.2 e.2 with hd|he
  · have h := drop_end hu hw3 (by simp) (x := (0:ℝ)+sx d*d.2) (Or.inr hx)
    have hc := cost_nonneg (show Positive [d] by simpa [Positive] using (positive_cons.mp hw).1) 0
    simp only [cost] at hc
    rw [min_eq_left hd,duration,cost]
    rw [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,hc]
  have h := drop_end hu hw1 (List.cons_ne_nil _ _) (x := 0) (Or.inl rfl)
  have hc := cost_nonneg hw2 (X (d::w) 0)
  rw [min_eq_right he,← List.cons_append,duration_append,cost_append]
  rw [List.length_cons,Nat.cast_add,Nat.cast_one] at h
  simp only [duration,add_zero] at *
  linarith only [h,hc]

theorem failed_turn (hw : Positive (d::w)) (hx : X (d::w) 0 = 0)
    (hn : ¬ High d w 0) (hu : 0 ≤ u) :
    3*u^2*duration (d::w) ≤ cost (d::w) 0 + (2*w.length-1)*u^3 := by
  have h := (credit hu hw 0).2 hn
  simpa only [hx,L,mul_zero,neg_zero,fee,lt_self_iff_false,ite_false,
    feeLast,ite_true,zero_add,add_zero] using h

end Switching.Four
