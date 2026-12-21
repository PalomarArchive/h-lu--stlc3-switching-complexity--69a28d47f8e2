module
public import MCSSStatementBase

public import SharpCap

@[expose] public section

/-! The centered linear and quadratic profiles and their antiderivatives.
The energy is exact even before passing to a limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

open MeasureTheory
namespace Profile

def linear (A h t : ℝ) := A*(t-h/2)
def lWeight (A h t : ℝ) := A*((t-h/2)^2/2-h^2/8)
def lSquare (A h t : ℝ) := A^2*((t-h/2)^3/3)

def quadratic (A h t : ℝ) := A*((t-h/2)^2/2-h^2/24)
def qWeight (A h t : ℝ) := A*((t-h/2)^3/6-h^2*(t-h/2)/24)
def qAnti (A h t : ℝ) := A*((t-h/2)^4/24-h^2*(t-h/2)^2/48)
def qSquare (A h t : ℝ) := A^2*((t-h/2)^5/20-h^2*(t-h/2)^3/72+h^4*(t-h/2)/576)

variable (A h t : ℝ)
theorem dl : HasDerivAt (linear A h) A t := by
  convert (((hasDerivAt_id' t).sub_const (h/2)).const_mul A) using 1
  · rfl
  exact (mul_one _).symm
theorem dlw : HasDerivAt (lWeight A h) (linear A h t) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert ((((h₁.fun_pow 2).div_const 2).sub_const (h^2/8)).const_mul A) using 1
  · rfl
  unfold linear
  norm_num only; ring
theorem dls : HasDerivAt (lSquare A h) ((linear A h t)^2) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert (((h₁.fun_pow 3).div_const 3).const_mul (A^2)) using 1
  · rfl
  unfold linear
  norm_num only; ring
theorem dq : HasDerivAt (quadratic A h) (linear A h t) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert ((((h₁.fun_pow 2).div_const 2).sub_const (h^2/24)).const_mul A) using 1
  · rfl
  unfold linear
  norm_num only; ring
theorem dqw : HasDerivAt (qWeight A h) (quadratic A h t) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert ((((h₁.fun_pow 3).div_const 6).fun_sub
    ((h₁.const_mul (h^2)).div_const 24)).const_mul A) using 1
  · rfl
  unfold quadratic
  norm_num only; ring
theorem dqa : HasDerivAt (qAnti A h) (qWeight A h t) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert ((((h₁.fun_pow 4).div_const 24).fun_sub
    (((h₁.fun_pow 2).const_mul (h^2)).div_const 48)).const_mul A) using 1
  · rfl
  unfold qWeight
  norm_num only; ring
theorem dqs : HasDerivAt (qSquare A h) ((quadratic A h t)^2) t := by
  have h₁ := (hasDerivAt_id' t).sub_const (h/2)
  convert (((((h₁.fun_pow 5).div_const 20).fun_sub
    (((h₁.fun_pow 3).const_mul (h^2)).div_const 72)).fun_add
    ((h₁.const_mul (h^4)).div_const 576)).const_mul (A^2)) using 1
  · rfl
  unfold quadratic
  norm_num only; ring

theorem lCost : (∫ t in (0:ℝ)..h, (linear A h t)^2) = A^2*h^3/12 := by
  have hc : Continuous (linear A h) := by unfold linear; fun_prop
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := h) (f := lSquare A h) (f' := fun t => (linear A h t)^2)
    (fun t _ => dls A h t) ((hc.pow 2).intervalIntegrable _ _)
  rw [h₁]; unfold lSquare; ring

theorem qCost : (∫ t in (0:ℝ)..h, (quadratic A h t)^2) = A^2*h^5/720 := by
  have hc : Continuous (quadratic A h) := by unfold quadratic; fun_prop
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := h) (f := qSquare A h) (f' := fun t => (quadratic A h t)^2)
    (fun t _ => dqs A h t) ((hc.pow 2).intervalIntegrable _ _)
  rw [h₁]; unfold qSquare; ring

variable {A h t}
theorem center (ht : t ∈ Icc 0 h) : |t-h/2| ≤ h/2 :=
  abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem width (ht : t ∈ Icc 0 h) : (t-h/2)^2 ≤ h^2/4 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (center ht) 2
  rw [sq_abs] at hh; linarith

theorem lBound (A : ℝ) (ht : t ∈ Icc 0 h) : |linear A h t| ≤ |A| * h/2 := by
  unfold linear; rw [abs_mul,mul_div_assoc]; gcongr
  exact center ht

theorem qBound (A : ℝ) (ht : t ∈ Icc 0 h) : |quadratic A h t| ≤ |A| * h^2/12 := by
  unfold quadratic; rw [abs_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [width ht,sq_nonneg h,sq_nonneg (t-h/2)]

theorem lWeight_bound (A : ℝ) (ht : t ∈ Icc 0 h) :
    |lWeight A h t| ≤ |A| * h^2 := by
  unfold lWeight; rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [width ht,sq_nonneg h,sq_nonneg (t-h/2)]

theorem qWeight_bound (A : ℝ) (ht : t ∈ Icc 0 h) :
    |qWeight A h t| ≤ |A| * h^3 := by
  have hh := ht.1.trans ht.2
  unfold qWeight
  rw [show (t-h/2)^3/6-h^2*(t-h/2)/24 = (t-h/2)*((t-h/2)^2/6-h^2/24) by ring,
    abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hb : |(t-h/2)^2/6-h^2/24| ≤ h^2 := by
    rw [abs_le]
    constructor <;> linarith only [width ht,sq_nonneg h,sq_nonneg (t-h/2)]
  apply (mul_le_mul (center ht) hb (abs_nonneg _) (by positivity)).trans
  linarith only [show 0 ≤ h^3 by positivity]
end Profile

end Switching.Two
