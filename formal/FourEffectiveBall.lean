module
public import MCSSStatementBase

public import FourUniform
public import PhysicalFourLaw

@[expose] public section

/-! An explicit error bound for the four-mode radius, uniform in N.
We set θ = 42 T^(2/3) in the direct polynomial correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


theorem effective_room {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ 1/8) :
    Correction.Small (σ^3) (42*σ^2) ∧ 42*σ^2 < 1 := by
  have he := pow_le_pow_left₀ hσ.le hs 2
  have hh : 42*σ^2 < 1 := by linarith only [he]
  refine ⟨⟨by positivity,by positivity,hh.le,?_,?_,?_⟩,hh⟩
  · linarith only [mul_le_mul_of_nonneg_right hs (pow_pos hσ 5).le,pow_pos hσ 5]
  · have h₁ : σ^9 ≤ 1/2 :=
      (pow_le_pow_left₀ hσ.le hs 9).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h₁ (pow_pos hσ 6).le]
  linarith only [pow_pos hσ 15]

theorem effective_radius (hT : 0 < T) (ht : T ≤ 1/512) (N : ℕ) :
    0 ≤ profile (N*T)-radius T N/T^5 ∧
    profile (N*T)-radius T N/T^5 ≤ 210*T^((2:ℝ)/3)+510*T ∧
    210*T^((2:ℝ)/3)+510*T ≤ 274*T^((2:ℝ)/3) := by
  let σ := T^((3:ℝ)⁻¹)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hT _
  have he : σ^3 = T := Real.rpow_inv_natCast_pow hT.le (by decide)
  have hs : σ ≤ 1/8 := (pow_le_pow_iff_left₀ hσ.le (by norm_num) (by decide : 3 ≠ 0)).mp
    (by rw [he]; norm_num; exact ht)
  have ha : T^((2:ℝ)/3) = σ^2 := by
    unfold σ
    rw [← Real.rpow_mul_natCast hT.le]
    norm_num
  obtain ⟨hh,h₁⟩ := effective_room hσ hs
  rw [he] at hh
  obtain ⟨hl,hu⟩ := uniform_bound hh h₁ (by linarith) N
  rw [ha]
  refine ⟨sub_nonneg.mpr hu,by linarith only [hl],?_⟩
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hs (pow_pos hσ 2).le,sq_nonneg σ]

theorem effective_ball (hT : 0 < T) (ht : T ≤ 1/512) (N : ℕ) :
    euclidean (max 0 (profile (N*T)-210*T^((2:ℝ)/3)-510*T)*T^5) ⊆
      Physical.segments field T N := by
  obtain ⟨_,hl,_⟩ := effective_radius hT ht N
  have hu : max 0 (profile (N*T)-210*T^((2:ℝ)/3)-510*T)*T^5 ≤ radius T N :=
    (le_div_iff₀ (pow_pos hT 5)).mp (max_le (normalized hT N).1 (by linarith only [hl]))
  rw [Physical.four_segments]
  intro q hq
  apply supremal_ball (radius_finite hT N)
  exact lt_of_lt_of_le hq (pow_le_pow_left₀ (by positivity) hu 2)

end Switching.Four
