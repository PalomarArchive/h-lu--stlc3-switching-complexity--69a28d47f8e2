module
public import MCSSStatementBase

public import DyadicPrediction

@[expose] public section

/-! Exact signed depth and horizontal residual for a finite sample.
The decimal error uses the actual prefix time in the denominator. -/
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

def heightSign (b : Bool) (z : Box) : Bool :=
  if b then decide (z.a+z.e < z.b) else decide (z.b+z.e < z.a)

variable {b₁ : Bool}

theorem correct_height (h : heightSign b₁ A₀ = true) (g : A₀.Has s) :
    0 < orient b₁ (-s) ∧ orient b₁ (-s) = |s| := by
  rw [Box.Has,Box.center,abs_le] at g
  cases b₁ with
  | false =>
    have hh := val_strict (show A₀.b+A₀.e < A₀.a from of_decide_eq_true h)
    rw [val_add] at hh
    have hp : 0 < s := by linarith
    simpa [orient,abs_of_pos hp] using hp
  | true =>
    have hh := val_strict (show A₀.a+A₀.e < A₀.b from of_decide_eq_true h)
    rw [val_add] at hh
    have hp : s < 0 := by linarith
    simpa [orient,abs_of_neg hp] using hp

noncomputable def signedDepth (p : Col) (t : ℝ) :=
  -p 3 / ((123196597/11287019520)*t^9)

noncomputable def residual (p : Col) (t : ℝ) := (|p 1|+|p 2|)/t^9

def depthTest (u : Vec) (d m : ℕ) :=
  roundedCheck (u.z.lower*scale^8*11287019520) (u.z.tight*scale^8*11287019520)
    (d^9*123196597) m 1000000 1

def residualTest (u : Vec) (d m k : ℕ) :=
  roundedCheck ((u.x.lower+u.y.lower)*scale^8) ((u.x.tight+u.y.tight)*scale^8)
    (d^9) m k 1 &&
  decide ((u.x.tight+u.y.tight)*scale^8*10^10 < d^9)

theorem depth_ok (g : u.Has p) (hd : 0 < d) (h : heightSign b₁ u.z = true)
    (ht : depthTest u d m = true) :
    0 < orient b₁ (-p 3) ∧ 0 < orient b₁ (signedDepth p (val d)) ∧
    Near (orient b₁ (signedDepth p (val d))) m 1000000 := by
  obtain ⟨h₁,h₂⟩ := correct_height h g.2.2
  have he : orient b₁ (signedDepth p (val d)) = |p 3|/val d^9/(123196597/11287019520) := by
    rw [← h₂]
    unfold signedDepth orient
    split <;> ring
  have h₃ : 0 < |p 3| := h₁.trans_eq h₂
  have h₄ := val_pos hd
  rw [he]
  exact ⟨h₁,by positivity,(g.2.2.range.ninth hd).depth.readout (by positivity) ht⟩

theorem residual_ok (g : u.Has p) (hd : 0 < d) (h : residualTest u d m k = true) :
    Near (residual p (val d)) m k ∧ residual p (val d) < 1/10^10 := by
  have hd' := val_pos hd
  have hv := (g.1.range.add g.2.1.range).ninth hd
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hv.readout (by positivity) h₁,?_⟩
  have h₃ := (Nat.cast_lt (α := ℝ)).mpr (of_decide_eq_true h₂)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₃
  have h₄ : (0:ℝ) < (↑(d^9:ℕ) : ℝ) := by positivity
  have h₅ := (mul_le_mul_of_nonneg_right hv.upper (by norm_num : (0:ℝ) ≤ 10^10)).trans_lt h₃
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 10^10)).mpr
  apply (mul_lt_mul_iff_of_pos_right h₄).mp
  rw [one_mul,mul_right_comm]
  exact h₅

end Switching.Certificate.Dyadic
