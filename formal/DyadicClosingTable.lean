module
public import MCSSStatementBase

public import DyadicElapsed
public import CertificateSup

@[expose] public section

/-! Finite return readouts. The contraction column is a rounded upper
bound from an enclosure algorithm, not the value of an observable.
Here the exact row test is bounded strictly below the upper end of
that printed decimal interval. The time column has both bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
variable {C : Cube} {N D K L : ℕ}

def closingTest (C : Cube) (u : Vec) (d N D L K : ℕ) :=
  C.safe && C.timeTest d N D && C.testRows u (2*L+1) (2*K) &&
    decide (C.boundTime d < 2*d ∧ 2*L+1 < 2*K)

noncomputable def upperLimit (L K : ℕ) := ((2*L+1:ℕ):ℝ)/((2*K:ℕ):ℝ)

theorem upper_round (hk : 0 < K) : upperLimit L K = (L:ℝ)/K+1/(2*K) := by
  have hp : (0:ℝ) < K := by exact_mod_cast hk
  unfold upperLimit
  push_cast
  field_simp

structure ClosingTable (W : List (ℝ × ℝ)) (C : Cube) (u : Vec) (N D L K : ℕ) : Prop where
  test : Test W C.point (val C.r) C.R (C.refined u)
  entire : ∀ t ∈ closedBall C.point (val C.r), Near (time W+total t) N D
  worst : Near (time W+(total C.point+3*val C.r)) N D
  bound : rowTest (endpoint (start W)) (asOp C.R) C.point (val C.r) < (L:ℝ)/K+1/(2*K)
  below : (L:ℝ)/K+1/(2*K) < 1
  root : ∃ t ∈ ball C.point (val C.r), Sample.positive t ∧
    Near (time W+total t) N D ∧ time W+total t < 2*time W ∧
    endpoint (start W) t = 0 ∧ Function.Bijective (fderiv ℝ (endpoint (start W)) t) ∧
    ∀ x ∈ closedBall C.point (val C.r), endpoint (start W) x = 0 → x = t

theorem closing_table (g : Block i₀ l Vec.zero u d n)
    (h : closingTest C u d N D L K = true) :
    ClosingTable (decode l) C u N D L K := by
  simp only [closingTest,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,ht⟩,hr⟩,hd,hk⟩ := h
  have hk' : 0 < K := by omega
  have hu : upperLimit L K < 1 :=
    (div_lt_one (by exact_mod_cast (by omega : 0 < 2*K))).mpr (by exact_mod_cast hk)
  obtain ⟨h₁,h₂,_⟩ := Cube.details hs
  have h₀ := Cube.refined_row hs hr g.end_state.1 g.end_state.2
  have htest : Test (decode l) C.point (val C.r) C.R (C.refined u) := by
    refine ⟨h₁,h₂,?_,fun _ ht => Cube.refined_jac hs hr g.end_state.1 g.end_state.2 ht,?_⟩
    · rw [g.time_eq,← Cube.terminal_time]
      have h₃ := val_strict hd
      rw [mul_comm (2:ℕ),val_mul,Nat.cast_ofNat,mul_comm] at h₃
      exact h₃
    intro i
    have hi := h₀ i
    rw [asOp_apply] at hi
    exact hi.trans hu
  refine ⟨htest,?_,?_,?_,?_,?_⟩
  · rw [g.time_eq]
    exact fun _ h => Cube.elapsed hs ht h
  · rw [g.time_eq,← Cube.terminal_time]
    exact Cube.printed_max ht
  · rw [← upper_round hk']
    exact htest.checked.row_max h₀
  · rwa [← upper_round hk']
  obtain ⟨t,ht',hp,hb,he,hbij,huniq⟩ := htest.regular_return
  refine ⟨t,ht',hp,?_,hb,he,hbij,huniq⟩
  rw [g.time_eq]
  exact Cube.elapsed hs ht (ball_subset_closedBall ht')

end Switching.Certificate.Dyadic
