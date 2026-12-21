module
public import MCSSStatementBase

public import DyadicDecimal

@[expose] public section

/-! The displayed asymptotic prediction is evaluated as a real number
at the actual prefix time. This calculation does not assume that the
prediction agrees with the attained depth. -/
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

def exponent : Kind → ℕ
  | .ends => 4
  | .interval => 2

def numerator : Kind → ℕ
  | .ends => 105815808
  | .interval => 1170450000

def denominator : Kind → ℕ
  | .ends => 3079914925
  | .interval => 295795029397

noncomputable def index : Kind → ℕ → ℝ → ℝ
  | .ends, n, t => n*t^2 / ((105815808/3079914925:ℝ)^((1:ℝ)/2))
  | .interval, n, t => n*t^((1:ℝ)/2) / ((1170450000/295795029397:ℝ)^((1:ℝ)/4))

noncomputable def prediction (i : Kind) (n : ℕ) (t : ℝ) := 1-1/(index i n t)^i.power

def top (i : Kind) (n d : ℕ) := n^i.power*d^(exponent i)*denominator i
def bottom (i : Kind) := scale^(exponent i)*numerator i

theorem index_nonneg (i : Kind) (n d : ℕ) : 0 ≤ index i n (val d) := by
  have h := val_nonneg d
  cases i <;> rw [index] <;> positivity

theorem power_pos (i : Kind) : 0 < i.power := by cases i <;> decide

theorem bottom_pos (i : Kind) : 0 < (bottom i : ℝ) := by
  have hs := positive
  cases i <;> rw [bottom,numerator] <;> push_cast <;> positivity

theorem power_value (i : Kind) (n d : ℕ) :
    (index i n (val d))^i.power * (bottom i:ℝ) = top i n d := by
  have hs := positive
  have h₁ := val_nonneg d
  cases i with
  | ends =>
    rw [Kind.power,index,div_pow,one_div,← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    simp only [top,bottom,exponent,denominator,numerator,Kind.power,val]
    push_cast
    field_simp
  | interval =>
    rw [Kind.power,index,div_pow,one_div,one_div,← Nat.cast_ofNat (R := ℝ) (n := 4),
      Real.rpow_inv_natCast_pow (by positivity) (by decide),mul_pow,
      ← Real.rpow_mul_natCast h₁]
    rw [show ((2:ℝ)⁻¹ * ((4:ℕ):ℝ)) = (2:ℕ) by norm_num,Real.rpow_natCast]
    simp only [top,bottom,exponent,denominator,numerator,Kind.power,val]
    push_cast
    field_simp

theorem index_bound (h : roundedCheck (top i₀ n d) (top i₀ n d) (bottom i₀)
    m 1000000 i₀.power = true) : Near (index i₀ n (val d)) m 1000000 :=
  Range.close ⟨(power_value _ _ _).ge,(power_value _ _ _).le⟩ (index_nonneg _ _ _)
    (power_pos _) h


def orient (positiveSign : Bool) (s : ℝ) : ℝ := if positiveSign then s else -s

def delta (i j : ℕ) := (i-j)+(j-i)
def larger (positiveSign : Bool) (i j : ℕ) := if positiveSign then j < i else i < j
instance (b : Bool) (i j : ℕ) : Decidable (larger b i j) := by unfold larger; split <;> infer_instance

variable {b₁ : Bool}

theorem oriented (h : larger b₁ i j) :
    orient b₁ ((i:ℝ)-j) = delta i j ∧ 0 < orient b₁ ((i:ℝ)-j) := by
  cases b₁
  · change i < j at h
    have hh : (i:ℝ) < j := by exact_mod_cast h
    simp only [orient,Bool.false_eq_true,ite_false,delta,Nat.sub_eq_zero_of_le h.le,zero_add,
      Nat.cast_sub h.le,neg_sub,sub_pos,hh,and_self]
  · change j < i at h
    have hh : (j:ℝ) < i := by exact_mod_cast h
    simp only [orient,ite_true,delta,Nat.sub_eq_zero_of_le h.le,add_zero,Nat.cast_sub h.le,
      sub_pos,hh,and_self]

theorem prediction_identity (h : 0 < top i₀ n d) :
    prediction i₀ n (val d) * (top i₀ n d:ℝ) = (top i₀ n d:ℝ) - bottom i₀ := by
  have ht : (0:ℝ) < top i₀ n d := by exact_mod_cast h
  rw [← power_value] at ht
  have hi := pos_of_mul_pos_left ht (bottom_pos _).le
  rw [prediction,← power_value]
  field_simp

theorem predicted (h : 0 < top i₀ n d) (hl : larger b₁ (top i₀ n d) (bottom i₀))
    (hr : roundedCheck (delta (top i₀ n d) (bottom i₀)) (delta (top i₀ n d) (bottom i₀))
      (top i₀ n d) m 1000000 1 = true) :
    0 < orient b₁ (prediction i₀ n (val d)) ∧ Near (orient b₁ (prediction i₀ n (val d))) m 1000000 := by
  let a := orient b₁ (prediction i₀ n (val d))
  have h₀ : a * (top i₀ n d:ℝ) = orient b₁ ((top i₀ n d:ℝ) - bottom i₀) := by
    rw [← prediction_identity h]
    unfold a orient
    split <;> ring
  have ht : (0:ℝ) < top i₀ n d := by exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := oriented hl
  rw [← h₀] at h₁ h₂
  have hpos := pos_of_mul_pos_left h₂ ht.le
  exact ⟨hpos,Range.readout ⟨h₁.ge,h₁.le⟩ hpos.le hr⟩

end Switching.Certificate.Dyadic
