module
public import MCSSStatementBase

public import FourRegular
public import FourRates

@[expose] public section

/-! One half of the optimal even word. There are n internal turns of
common amplitude r. The initial and final amplitudes may differ from r.
Throughout the block the second velocity has one fixed sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

variable {a b s : ℝ} {m n : ℕ}

def side : ℕ → Bool → Bool → ℝ → ℝ → ℝ → Word
  | 0, i, j, a, _, b => [((!i,j),a+b)]
  | n+1, i, j, a, r, b => ((!i,j),a+r)::side n (!i) j r r b

def face : ℕ → Bool → Bool
  | 0, i => !i
  | n+1, i => face n (!i)

theorem side_pos (n : ℕ) (i j : Bool) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a+b) (hr : 0 < r) : Positive (side n i j a r b) := by
  induction n generalizing a i with
  | zero => simp [side,Positive,hab]
  | succ n ih =>
    exact positive_cons.mpr ⟨add_pos_of_nonneg_of_pos ha hr,ih _ hr.le (add_pos_of_pos_of_nonneg hr hb)⟩

@[simp] theorem side_length (n : ℕ) (i j : Bool) (a r b : ℝ) :
    (side n i j a r b).length = n+1 := by
  induction n generalizing i a <;> simp [side, *]

def span (n : ℕ) (a r b : ℝ) := a+2*n*r+b

theorem span_succ (n : ℕ) (a r b : ℝ) :
    span (n+1) a r b = a+r+span n r r b := by unfold span; push_cast; ring

@[simp] theorem side_time (n : ℕ) (i j : Bool) (a r b : ℝ) :
    duration (side n i j a r b) = span n a r b := by
  induction n generalizing i a with
  | zero => simp [side,duration,span]
  | succ n ih => rw [side,duration,ih,span_succ]

theorem side_y (n : ℕ) (i j : Bool) (a r b y : ℝ) :
    Y (side n i j a r b) y = y+sgn j*span n a r b ∧
    gain (side n i j a r b) y = 16*sgn j*((y+sgn j*span n a r b)^5-y^5) := by
  induction n generalizing y i a with
  | zero => simp [side,Y,gain,sy,span,yGain]
  | succ n ih =>
    rw [side,Y,gain,span_succ]
    obtain ⟨h1,h2⟩ := ih (!i) r (y+sgn j*(a+r))
    rw [show sy ((!i,j),a+r) = sgn j by rfl]
    rw [h1,h2]
    simp only [yGain]
    constructor <;> ring

theorem cross (i : Bool) (a b : ℝ) :
    sgn i*a+sgn (!i)*(a+b) = sgn (!i)*b ∧
    xCost (!i) (sgn i*a) (a+b) = 4*(a^3+b^3) := by
  cases i <;> simp [xCost,sgn] <;> ring

theorem side_x (n : ℕ) (i j : Bool) (a r b : ℝ) :
    X (side n i j a r b) (sgn i*a) = sgn (face n i)*b ∧
    cost (side n i j a r b) (sgn i*a) = 4*(a^3+2*n*r^3+b^3) := by
  induction n generalizing i a with
  | zero => simpa [side,X,sx,face,cost] using cross i a b
  | succ n ih =>
    simp only [side,X,sx,cost,face]
    rw [(cross i a r).1,(cross i a r).2,(ih (!i) r).1,(ih (!i) r).2]
    push_cast
    exact ⟨rfl,by ring⟩

def saw (m : ℕ) (r s a : ℝ) :=
  side (m+1) false true 0 s a ++ side (m+2) (face (m+1) false) false a r 0

@[simp] theorem saw_length (m : ℕ) (r s a : ℝ) :
    (saw m r s a).length = (2*m+4)+1 := by simp [saw]; omega

theorem saw_head (m : ℕ) (r s a : ℝ) :
    ∃ x y w, saw m r s a = headWord x y w := by
  cases m <;> exact ⟨_,_,_,rfl⟩

theorem saw_pos (m : ℕ) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) : Positive (saw m r s a) :=
  positive_append.mpr ⟨side_pos _ _ _ le_rfl ha.le (by linarith) hs,
    side_pos _ _ _ ha.le le_rfl (by linarith) hr⟩

theorem saw_return (m : ℕ) (r s a t : ℝ)
    (h1 : span (m+1) 0 s a = t) (h2 : span (m+2) a r 0 = t) :
    duration (saw m r s a) = 2*t ∧
    run (saw m r s a) 0 =
      (0,0,8*(((m:ℝ)+1)*s^3+((m:ℝ)+2)*r^3+a^3)-(2*t)^5) := by
  let i := face (m+1) false
  have hx := side_x (m+1) false true 0 s a
  rw [mul_zero] at hx
  have hy := side_y (m+1) false true 0 s a 0
  have hx' := side_x (m+2) i false a r 0
  have hy' := side_y (m+2) i false a r 0 t
  simp only [h1,h2,sgn,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,zero_add] at hy hy'
  rw [saw,duration_append,side_time,side_time,h1,h2]
  refine ⟨by ring,?_⟩
  change run _ (0,0,0) = _
  rw [account,X_append,Y_append,cost_append,gain_append,hx.1,hx.2,hy.1,hy.2]
  unfold i at hx' hy'
  rw [hx'.1,hx'.2,hy'.1,hy'.2]
  push_cast
  simp only [mul_zero,Prod.mk.injEq,true_and]
  constructor <;> ring

theorem saw_time (m : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+4) (a : ℝ) :
    span (m+1) 0 (high n*a) a = effective n*a ∧
    span (m+2) a (low n*a) 0 = effective n*a := by
  obtain ⟨h1,h2⟩ := balance n
  subst n
  unfold span
  push_cast
  constructor <;> linarith only [congrArg (fun z => z*a) h1,congrArg (fun z => z*a) h2]

theorem saw_cubic (m : ℕ) {n : ℝ} (hn : n = 2*(m:ℝ)+4) (a : ℝ) :
    ((m:ℝ)+1)*(high n*a)^3+((m:ℝ)+2)*(low n*a)^3+a^3 = effective n*a^3 := by
  subst n
  have hb := rates_bill (show (2:ℝ) < 2*(m:ℝ)+4 by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith only [congrArg (fun z => z*a^3) hb]

theorem optimal_even (m : ℕ) :
    ∃ (a b : ℝ) (w : Word), Positive (headWord a b w) ∧
      (headWord a b w).length = (2*m+4)+1 ∧
      duration (headWord a b w) = 1/effective (2*(m:ℝ)+4) ∧ run (headWord a b w) 0 = 0 := by
  let n := 2*(m:ℝ)+4
  have hn : 4 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α := ℝ) m]
  let q := 1/(2*(effective n)^2)
  have hD := effective_pos hn
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨hl,hhl,_⟩ := rates (show 2 < n by linarith)
  have hh := hl.trans_le hhl
  obtain ⟨ht,ht'⟩ := saw_time m (n := n) rfl q
  obtain ⟨h1,h2⟩ := saw_return m _ _ _ _ ht ht'
  obtain ⟨a,b,w,hw⟩ := saw_head m (low n*q) (high n*q) q
  rw [saw_cubic m (n := n) rfl] at h2
  refine ⟨a,b,w,?_⟩
  rw [← hw,h1,h2,saw_length]
  refine ⟨saw_pos _ (by positivity) (by positivity) hq,rfl,?_,?_⟩
  · change 2*(effective n*q) = 1/effective n
    unfold q
    field_simp
  · change _ = ((0,0,0):State)
    unfold q
    simp only [Prod.mk.injEq,true_and]
    field_simp
    ring

theorem even_suffices (hn : 4 ≤ N) (he : Even N)
    (ht : 1/effective N < T) : (0:State) ∈ interior (reach T N) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, N = 2*m+4 := by
    obtain ⟨n,hn'⟩ := he
    exact ⟨n-2,by omega⟩
  subst N
  push_cast at ht
  obtain ⟨a,b,w,hw,hl,h1,h2⟩ := optimal_even m
  exact regular_return hw hl.le (h1.trans_lt ht) h2

end Switching.Four
