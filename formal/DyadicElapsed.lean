module
public import MCSSStatementBase

public import DyadicOctants

@[expose] public section

/-! Every duration triple in the closed witness cube gives the
same printed return time to six significant figures. -/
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

namespace Cube

def timeTest (C : Cube) (d N D : ℕ) :=
  decide (6*C.r ≤ C.boundTime d) &&
    roundedCheck (C.boundTime d-6*C.r) (C.boundTime d) scale N D 1

theorem elapsed (g : C.safe = true) (h : C.timeTest d N D = true)
    (ht : t ∈ closedBall C.point (val C.r)) :
    Near (val d+total t) N D := by
  obtain ⟨hle,hread⟩ := Bool.and_eq_true_iff.mp h
  have h₀ := of_decide_eq_true hle
  have hlo : total C.point ≤ total t + 3*val C.r := by
    rw [mem_closedBall,dist_eq_norm,by_rows] at ht
    have h₁ (j : Fin 3) : Certificate.row j C.point ≤ Certificate.row j t+val C.r := by
      have hh := ht j
      rw [map_sub,abs_le] at hh
      linarith
    have ha : C.point.1 ≤ t.1+val C.r := h₁ 0
    have hb : C.point.2.1 ≤ t.2.1+val C.r := h₁ 1
    have hc : C.point.2.2 ≤ t.2.2+val C.r := h₁ 2
    unfold total
    linarith only [ha,hb,hc]
  obtain ⟨hp,hu⟩ := Sample.cube ht (details g).2.1
  have hs : 0 ≤ val d+total t := add_nonneg (val_nonneg _)
    (add_nonneg (add_nonneg hp.1.le hp.2.1.le) hp.2.2.le)
  refine Range.readout ?_ hs hread
  constructor
  · have h₁ : val (C.boundTime d-6*C.r) ≤ val d+total t := by
      have hh : val (C.boundTime d-6*C.r) = val (C.boundTime d)-val (6*C.r) := by
        simp only [val,Nat.cast_sub h₀,sub_div]
      rw [hh,terminal_time,mul_comm (6:ℕ),val_mul,Nat.cast_ofNat]
      linarith
    exact (val_rate _).ge.trans (mul_le_mul_of_nonneg_right h₁ positive.le)
  have h₂ : val d+total t ≤ val (C.boundTime d) := by
    rw [terminal_time]
    exact add_le_add_right hu _
  exact (mul_le_mul_of_nonneg_right h₂ positive.le).trans_eq (val_rate _)

theorem printed_max (h : C.timeTest d N D = true) :
    Near (val (C.boundTime d)) N D := by
  have h₀ := val_range (C.boundTime d)
  exact Range.readout ⟨le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) h₀.lower,h₀.upper⟩
    (val_nonneg _) (Bool.and_eq_true_iff.mp h).2

end Cube

end Switching.Certificate.Dyadic
