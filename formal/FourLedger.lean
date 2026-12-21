module
public import MCSSStatementBase

public import SwitchLower
public import SwitchGeometry

@[expose] public section

/-! Exact accounting of the two independent horizontal motions. The
word, its duration and the original ODE semantics are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

abbrev sx (d : Piece) := sgn d.1.1
abbrev sy (d : Piece) := sgn d.1.2

def X : Word → ℝ → ℝ
  | [], x => x
  | d::w, x => X w (x+sx d*d.2)
def Y : Word → ℝ → ℝ
  | [], y => y
  | d::w, y => Y w (y+sy d*d.2)
def cost : Word → ℝ → ℝ
  | [], _ => 0
  | d::w, x => xCost d.1.1 x d.2 + cost w (x+sx d*d.2)
def gain : Word → ℝ → ℝ
  | [], _ => 0
  | d::w, y => yGain d.1.2 y d.2 + gain w (y+sy d*d.2)

theorem account (w : Word) (x y z : ℝ) :
    run w (x,y,z) = (X w x,Y w y,z + cost w x - gain w y) := by
  induction w generalizing x y z with
  | nil => simp [run,X,Y,cost,gain]
  | cons d w ih =>
    simp only [run,flow,ih,X,Y,cost,gain,sx,sy,Prod.mk.injEq,true_and]
    ring

theorem endpoint {q : State} (he : run w 0 = q) :
    X w 0 = q.1 ∧ Y w 0 = q.2.1 ∧ cost w 0 - gain w 0 = q.2.2 := by
  change run w (0,0,0) = q at he
  rw [account,zero_add] at he
  exact ⟨congrArg Prod.fst he,congrArg (fun r => r.2.1) he,congrArg (fun r => r.2.2) he⟩

@[simp] theorem X_append (w v : Word) (x : ℝ) : X (w++v) x = X v (X w x) := by
  induction w generalizing x <;> simp [X, *]

@[simp] theorem Y_append (w v : Word) (y : ℝ) : Y (w++v) y = Y v (Y w y) := by
  induction w generalizing y <;> simp [Y, *]

@[simp] theorem cost_append (w v : Word) (x : ℝ) :
    cost (w++v) x = cost w x + cost v (X w x) := by
  induction w generalizing x <;> simp [cost,X, *,add_assoc]

@[simp] theorem gain_append (w v : Word) (y : ℝ) :
    gain (w++v) y = gain w y + gain v (Y w y) := by
  induction w generalizing y <;> simp [gain,Y, *,add_assoc]

theorem X_add (w : Word) (x y : ℝ) : X w (x+y) = X w x + y := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [X,add_right_comm,ih,X]

theorem Y_add (w : Word) (x y : ℝ) : Y w (x+y) = Y w x + y := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [Y,add_right_comm,ih,Y]

theorem X_translate (w : Word) (x : ℝ) : X w x = X w 0 + x := by simpa using X_add w 0 x
theorem Y_translate (w : Word) (y : ℝ) : Y w y = Y w 0 + y := by simpa using Y_add w 0 y

theorem duration_pos (hw : Positive w) (hn : w ≠ []) : 0 < duration w := by
  cases w with
  | nil => contradiction
  | cons d w =>
    obtain ⟨h,hw⟩ := positive_cons.mp hw
    exact add_pos_of_pos_of_nonneg h (duration_nonneg hw)

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
theorem sgn_flip (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
theorem sgn_mul (b : Bool) (x : ℝ) : sgn b * (sgn b * x) = x := by
  cases b <;> simp [sgn]

theorem x_cost_eq (b : Bool) (h x : ℝ) :
    xCost b x h = h^3 + 3*h*(2*x + sgn b*h)^2 := by
  cases b <;> unfold xCost <;> norm_num [sgn] <;> ring

theorem cost_nonneg (hw : Positive w) (x : ℝ) : 0 ≤ cost w x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    rw [cost,x_cost_eq]
    exact add_nonneg (by positivity) (ih hw _)

theorem reach_mono {n : ℕ} (hn : N ≤ n) : reach T N ⊆ reach T n := by
  rintro q ⟨w,hne,hw,hlen,ht,he⟩
  exact ⟨w,hne,hw,by omega,ht,he⟩

end Switching.Four
