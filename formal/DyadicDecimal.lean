module
public import MCSSStatementBase

public import DyadicRows

@[expose] public section

/-! Rational enclosures certify the decimal columns of the sample
table. A rounding test is strict on both sides of the half unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}
variable {A₀ B₀ F₀ : Box}
variable {u v : Vec}
open Sample Two
variable {d f m : ℕ} {l l' : Data} {w : Vec} {i₀ : Kind}
variable {r s : ℝ} {z t : State} {J : Fin 3 → Vec}
variable {W : List (ℝ × ℝ)} {R : Rows} {j₀ : Fin 3}
variable {N D K L : ℕ}
variable {ι : Type} {V : ι → State → State}
variable {a₀ b₀ m₀ q₀ : ℕ} {s₀ y₀ : ℝ} {A₁ : Box}

def Near (s : ℝ) (n d : ℕ) : Prop :=
  0 < d ∧ |s - (n:ℝ)/d| < 1/(2*d)

def roundedCheck (a b d n m k : ℕ) : Bool :=
  decide (0 < n ∧ 0 < m ∧ 0 < d ∧ (2*n-1)^k*d < (2*m)^k*a ∧
    (2*m)^k*b < (2*n+1)^k*d)

structure Range (s : ℝ) (a b d : ℕ) : Prop where
  lower : (a:ℝ) ≤ s*d
  upper : s*d ≤ b

theorem Range.close (g : Range (s^k) i j d) (hs : 0 ≤ s) (hk : 0 < k)
    (h : roundedCheck i j d n m k = true) : Near s n m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := of_decide_eq_true h
  have ha : (1:ℕ) ≤ 2*n := by omega
  have h₀ : (0:ℝ) < d := by exact_mod_cast h₃
  have hm : (0:ℝ) < m := by exact_mod_cast h₂
  have h₆ : (2*(n:ℝ)-1)^k*d < (2*(m:ℝ))^k*i := by
    have h' := (Nat.cast_lt (α := ℝ)).mpr h₄
    push_cast [Nat.cast_sub ha] at h'
    exact h'
  have h₇ : (2*(m:ℝ))^k*j < (2*(n:ℝ)+1)^k*d := by exact_mod_cast h₅
  have h₈ : 2*(n:ℝ)-1 < 2*(m:ℝ)*s := by
    have h' := h₆.trans_le (mul_le_mul_of_nonneg_left g.lower (by positivity))
    rw [← mul_assoc,← mul_pow] at h'
    exact (pow_lt_pow_iff_left₀ (sub_nonneg.mpr (by exact_mod_cast ha)) (by positivity) hk.ne').mp
        ((mul_lt_mul_iff_of_pos_right h₀).mp h')
  have h₉ : 2*(m:ℝ)*s < 2*(n:ℝ)+1 := by
    have h' := (mul_le_mul_of_nonneg_left g.upper (by positivity :
      0 ≤ (2*(m:ℝ))^k)).trans_lt h₇
    rw [← mul_assoc,← mul_pow] at h'
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
      ((mul_lt_mul_iff_of_pos_right h₀).mp h')
  refine ⟨h₂,?_⟩
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

theorem Range.readout (g : Range s i j d) (hs : 0 ≤ s)
    (h : roundedCheck i j d n m 1 = true) : Near s n m :=
  Range.close (by simpa using g : Range (s^1) i j d) hs Nat.one_pos h

theorem val_rate (d : ℕ) : val d * scale = d := div_mul_cancel₀ _ positive.ne'

theorem val_range (d : ℕ) : Range (val d) d d scale :=
  ⟨(val_rate d).ge,(val_rate d).le⟩


def Box.lower (u : Box) := (u.a-u.b)+(u.b-u.a)-u.e

theorem Box.Has.range (h : A₀.Has s) : Range |s| A₀.lower A₀.tight scale := by
  constructor
  · by_cases hc : A₀.e ≤ (A₀.a-A₀.b)+(A₀.b-A₀.a)
    · have h' : val ((A₀.a-A₀.b)+(A₀.b-A₀.a)) ≤ |s| + val A₀.e := by
        rw [← Box.center_eq,← sub_sub_cancel s A₀.center]
        exact (abs_sub _ _).trans (add_le_add_right h _)
      rw [Box.lower,Nat.cast_sub hc]
      have h'' := mul_le_mul_of_nonneg_right h' positive.le
      rw [val_rate,add_mul,val_rate] at h''
      linarith
    rw [Box.lower,Nat.sub_eq_zero_of_le (not_le.mp hc).le,Nat.cast_zero]
    exact mul_nonneg (abs_nonneg _) positive.le
  exact (mul_le_mul_of_nonneg_right h.tight positive.le).trans_eq (val_rate _)

theorem Range.add (g : Range s i j d) (h : Range r a₀ b₀ d) :
    Range (s+r) (i+a₀) (j+b₀) d := by
  constructor
  · rw [Nat.cast_add,add_mul]
    exact add_le_add g.lower h.lower
  rw [Nat.cast_add,add_mul]
  exact add_le_add g.upper h.upper

theorem Range.ninth (g : Range s i j scale) (hd : 0 < d) :
    Range (s/(val d)^9) (i*scale^8) (j*scale^8) (d^9) := by
  have hs := positive
  have ht : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : s/val d^9*((d^9:ℕ):ℝ) = s*scale*(scale:ℝ)^8 := by
    rw [val,Nat.cast_pow]
    field_simp
  constructor
  · rw [he,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right g.lower (by positivity)
  rw [he,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right g.upper (by positivity)

theorem Range.depth (g : Range s i j d) :
    Range (s/(123196597/11287019520)) (i*11287019520) (j*11287019520) (d*123196597) := by
  constructor
  · push_cast
    linarith only [g.lower]
  push_cast
  linarith only [g.upper]

end Switching.Certificate.Dyadic
