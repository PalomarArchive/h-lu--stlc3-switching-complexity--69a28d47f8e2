module
public import MCSSStatementBase

public import CertificateRows

@[expose] public section

/-! Fixed-point arithmetic for independently checking the finite samples.
A box has centre (a-b)/scale and radius e/scale. The two natural
numerators keep the kernel reductions entirely in natural arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology


def scale : ℕ := 2^1152

structure Box where
  a : ℕ
  b : ℕ
  e : ℕ

noncomputable def val (n : ℕ) : ℝ := n / (scale : ℝ)
variable {i j k n : ℕ} {a b r x y z : ℝ} {u v w : Box}

theorem positive : 0 < (scale : ℝ) := by
  exact_mod_cast (show 0 < scale by unfold scale; positivity)

@[simp] theorem val_add (i j : ℕ) : val (i+j) = val i + val j := by
  unfold val
  rw [Nat.cast_add,add_div]

@[simp] theorem val_zero : val 0 = 0 := by rw [val,Nat.cast_zero,zero_div]

@[simp] theorem val_scale : val scale = 1 := div_self positive.ne'

theorem val_mul (i j : ℕ) : val (i*j) = val i * j := by
  rw [val,val,Nat.cast_mul]
  ring

theorem scaled_mul (i j : ℕ) : val (i*j) / scale = val i * val j := by
  rw [val_mul, mul_div_assoc]
  rfl

theorem val_nonneg (i : ℕ) : 0 ≤ val i := div_nonneg (Nat.cast_nonneg _) positive.le

theorem val_pos (hi : 0 < i) : 0 < val i := div_pos (by exact_mod_cast hi) positive

theorem val_mono (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) positive.le

theorem val_strict (h : i < j) : val i < val j :=
  div_lt_div_of_pos_right (by exact_mod_cast h) positive

theorem rounded (i : ℕ) (hj : 0 < j) :
    val (i/j) ≤ val i / j ∧ val i / j ≤ val (i/j)+val 1 := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [le_div_iff₀ hp,div_le_iff₀ hp,← val_add,← val_mul,← val_mul]
  exact ⟨val_mono (Nat.div_mul_le_self _ _),val_mono (by rw [Nat.add_mul,Nat.one_mul]; exact (Nat.lt_div_mul_add hj).le)⟩

theorem difference (i k : ℕ) (hj : 0 < j) :
    |(val i/j - val k/j) - (val (i/j)-val (k/j))| ≤ val 1 := by
  obtain ⟨h₁,h₂⟩ := rounded i hj
  obtain ⟨h₃,h₄⟩ := rounded k hj
  rw [abs_le]
  constructor <;> linarith

namespace Box

def zero : Box := ⟨0,0,0⟩
def one : Box := ⟨scale,0,0⟩
def fixed (a : ℕ) : Box := ⟨a,0,0⟩
def neg (u : Box) : Box := ⟨u.b,u.a,u.e⟩
def add (u v : Box) : Box := ⟨u.a+v.a,u.b+v.b,u.e+v.e⟩
def scl (u : Box) (n : ℕ) : Box := ⟨u.a*n,u.b*n,u.e*n⟩
def mul (u v : Box) : Box :=
  ⟨(u.a*v.a+u.b*v.b)/scale,(u.a*v.b+u.b*v.a)/scale,
   ((u.a+u.b+u.e)*v.e+(v.a+v.b)*u.e)/scale+2⟩
def quo (u : Box) (n : ℕ) : Box := ⟨u.a/n,u.b/n,u.e/n+2⟩
def upper (u : Box) := u.a+u.b+u.e
def tight (u : Box) := (u.a-u.b)+(u.b-u.a)+u.e
def pad (u : Box) (n : ℕ) : Box := ⟨u.a,u.b,u.e+n⟩
noncomputable def center (u : Box) := val u.a-val u.b
def Has (u : Box) (x : ℝ) : Prop := |x-u.center| ≤ val u.e

end Box

end Switching.Certificate.Dyadic
