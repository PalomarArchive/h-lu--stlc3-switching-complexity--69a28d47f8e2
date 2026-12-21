module
public import MCSSStatementBase

public import DyadicUnit

@[expose] public section

/-! Inclusion proofs for the arithmetic operations. No rounding mode or
machine precision is assumed. All divisions below are natural quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

variable {i j k n : ℕ} {a b r x y z : ℝ} {u v w : Box}

namespace Box

theorem has_zero : zero.Has 0 := by simp only [Has,zero,center,val_zero,sub_zero,abs_zero,le_refl]
theorem has_one : one.Has 1 := by
  simp only [Has,one,center,val_zero,val_scale,sub_zero,sub_self,abs_zero,le_refl]
theorem has_fixed (n : ℕ) : (fixed n).Has (val n) := by
  simp only [Has,fixed,center,val_zero,sub_zero,sub_self,abs_zero,le_refl]
theorem has_center (u : Box) : u.Has u.center := by
  rw [Has,sub_self,abs_zero]
  exact val_nonneg _

theorem Has.neg (hx : u.Has x) : u.neg.Has (-x) := by
  rw [Has,Box.neg,center]
  change |-x-(val u.b-val u.a)| ≤ val u.e
  rw [show -x-(val u.b-val u.a) = -(x-u.center) by unfold center; ring,abs_neg]
  exact hx

theorem Has.add (hx : u.Has x) (hy : v.Has y) : (u.add v).Has (x+y) := by
  simp only [Has,Box.add,center,val_add]
  rw [show x+y-(val u.a+val v.a-(val u.b+val v.b)) = x-u.center+(y-v.center) by
    unfold center; ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Has.scl (hx : u.Has x) (n : ℕ) : (u.scl n).Has (n*x) := by
  simp only [Has,Box.scl,center,val_mul]
  rw [show n*x-(val u.a*n-val u.b*n) = (x-u.center)*n by unfold center; ring,
    abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)

theorem Has.pad (hx : u.Has x) (h : |y-x| ≤ val n) : (u.pad n).Has y := by
  change |y-u.center| ≤ val (u.e+n)
  rw [val_add,add_comm,← sub_add_sub_cancel y x]
  exact (abs_add_le _ _).trans (add_le_add h hx)

theorem center_le (u : Box) : |u.center| ≤ val (u.a+u.b) := by
  rw [center,val_add]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (val_nonneg _),abs_of_nonneg (val_nonneg _)])

theorem Has.upper (hx : u.Has x) : |x| ≤ val u.upper := by
  rw [Box.upper,val_add,add_comm,← sub_add_cancel x u.center]
  exact (abs_add_le _ _).trans (add_le_add hx (center_le _))

theorem center_eq (u : Box) : |u.center| = val ((u.a-u.b)+(u.b-u.a)) := by
  rw [center,val_add]
  rcases le_total u.a u.b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (val_mono h)),Nat.sub_eq_zero_of_le h,val_zero,zero_add]
    simp only [val,Nat.cast_sub h,sub_div,neg_sub]
  · rw [abs_of_nonneg (sub_nonneg.mpr (val_mono h)),Nat.sub_eq_zero_of_le h,val_zero,add_zero]
    simp only [val,Nat.cast_sub h,sub_div]

theorem Has.tight (hx : u.Has x) : |x| ≤ val u.tight := by
  rw [Box.tight,val_add,← center_eq,add_comm,← sub_add_cancel x u.center]
  exact (abs_add_le _ _).trans (add_le_add_left hx _)

theorem Has.quo (hx : u.Has x) (hn : 0 < n) : (u.quo n).Has (x/n) := by
  have hd := difference u.a u.b hn
  have h := (div_le_div_of_nonneg_right hx (Nat.cast_nonneg n)).trans (rounded u.e hn).2
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_div,sub_div] at h
  simp only [center,sub_div] at h
  simp only [Has,Box.quo,center,val_add,show (2:ℕ) = 1+1 from rfl]
  rw [← sub_add_sub_cancel (x/n) (val u.a/n-val u.b/n)]
  exact (abs_add_le _ _).trans ((add_le_add h hd).trans_eq (by ring))


theorem Has.mul (hx : u.Has x) (hy : v.Has y) : (u.mul v).Has (x*y) := by
  have hs : 0 < scale := Nat.cast_pos.mp positive
  let d := (u.a+u.b+u.e)*v.e+(v.a+v.b)*u.e
  have h₀ : |x*y-u.center*v.center| ≤ val d / scale := by
    rw [show x*y-u.center*v.center = x*(y-v.center)+(x-u.center)*v.center by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,show val d = val ((u.a+u.b+u.e)*v.e) + val ((v.a+v.b)*u.e) from
      val_add _ _,add_div,scaled_mul,scaled_mul,mul_comm (val (v.a+v.b))]
    exact add_le_add (mul_le_mul hx.upper hy (abs_nonneg _) (val_nonneg _))
      (mul_le_mul hx (center_le _) (abs_nonneg _) (val_nonneg _))
  have hd : |u.center*v.center - (u.mul v).center| ≤ val 1 := by
    have h := difference (u.a*v.a+u.b*v.b) (u.a*v.b+u.b*v.a) hs
    rw [val_add,val_add,add_div,add_div,scaled_mul,scaled_mul,scaled_mul,scaled_mul] at h
    rw [show u.center*v.center =
        val u.a*val v.a + val u.b*val v.b - (val u.a*val v.b + val u.b*val v.a) by
      unfold center; ring]
    exact h
  change |x*y-(u.mul v).center| ≤ val (d/scale+2)
  rw [← sub_add_sub_cancel (x*y) (u.center*v.center),val_add,
    show val 2 = val 1+val 1 from val_add 1 1]
  exact (abs_add_le _ _).trans ((add_le_add (h₀.trans (rounded d hs).2) hd).trans_eq
    (add_assoc _ _ _))

end Box

end Switching.Certificate.Dyadic
