module
public import MCSSStatementBase

public import FourRankTube
public import FourUniform

@[expose] public section

/-! Appending the four-piece block to an actual odd-budget word. The
same prefix works for every target in the physical Euclidean ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C s a₀ b₀ : ℝ} {F : State → State} {p : State}


variable {ε θ : ℝ} {m : ℕ}

theorem short_correction (he : 0 < ε) (he' : ε < 1) (ht : 0 < θ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ B : ℝ, 0 < B → B ≤ T^5 → ∀ p ∈ euclidean ((1-ε)*B),
      ∃ w : Word, Positive w ∧ w.length = 4 ∧ duration w < θ*T ∧ run w (0,0,-B) = p := by
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (correct he he')
  filter_upwards [Two.small_pos,Two.small_power 1 (pow_pos hd 3) (by decide : 0 < 5),
    Two.small_pow 1 (pow_pos (div_pos ht (by norm_num : (0:ℝ) < 4)) 3) (by decide : 3 < 5)]
    with T hT h₁ h₂ B hB hb p hp
  obtain ⟨σ,hσ,h₃⟩ : ∃ σ : ℝ, 0 < σ ∧ σ^3 = B :=
    ⟨_,Real.rpow_pos_of_pos hB _,Real.rpow_inv_natCast_pow hB.le (by decide)⟩
  rw [one_mul] at h₁ h₂
  have h₄ : σ ≤ d := (pow_le_pow_iff_left₀ hσ.le hd.le (by decide : 3 ≠ 0)).mp
    (h₃.le.trans (hb.trans h₁))
  have h₅ : σ ≤ (θ/4)*T :=
    (pow_le_pow_iff_left₀ hσ.le (by positivity) (by decide : 3 ≠ 0)).mp
      (by rw [mul_pow]; exact h₃.le.trans (hb.trans h₂))
  have hv := hh (show σ ∈ Ioc 0 d from ⟨hσ,h₄⟩)
  simp only [mem_ofPred_eq,h₃] at hv
  obtain ⟨w,hw,hl,hv,he⟩ := hv p hp
  exact ⟨w,hw,hl,by linarith only [hv,h₅],he⟩

def depthFactor (m : ℕ) (θ T : ℝ) :=
  (1-θ)^5-(1-θ)^3*(((count m:ℝ)*T)⁻¹)^2

theorem price_estimate (hθ : 0 < θ) (hθ' : θ < 1) (h : 1 ≤ (count m:ℝ)*T) :
    profile (count m*T)-5*θ ≤ depthFactor m θ T ∧ depthFactor m θ T ≤ 1 := by
  have ha : 0 < 1-θ := by linarith
  have hb : 1-θ ≤ 1 := by linarith
  have h₂ := one_add_mul_le_pow (show -2 ≤ -θ by linarith) 5
  have h₃ := mul_le_of_le_one_left (sq_nonneg (((count m:ℝ)*T)⁻¹)) (pow_le_one₀ ha.le hb (n := 3))
  rw [profile_active h]
  unfold depthFactor
  push_cast at h₂
  exact ⟨by linarith only [h₂,h₃],(sub_le_self _ (by positivity)).trans (pow_le_one₀ ha.le hb)⟩

theorem recovery (hθ : 0 < θ) (hθ' : θ < 1) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ m : ℕ, 0 < depthFactor m θ T →
      ∃ w : Word, Positive w ∧ w.length = count m+1 ∧ duration w = (1-θ)*T ∧
        run w 0 = (0,0,-(depthFactor m θ T*T^5)) ∧
        ∀ p ∈ euclidean ((1-θ)*(depthFactor m θ T*T^5)), ∃ v : Word, Positive v ∧
          v.length = 4 ∧ duration (w++v) < T ∧ run (w++v) 0 = p := by
  filter_upwards [Two.small_pos,short_correction hθ hθ' hθ] with T hT hh m h
  have hv : depthFactor m θ T ≤ 1 :=
    (sub_le_self _ (by have h := sub_pos.mpr hθ'; positivity)).trans
      (pow_le_one₀ (sub_nonneg.mpr hθ'.le) (by linarith))
  obtain ⟨w,hw,hl,ht,hx⟩ := trial_depth m hT (sub_pos.mpr hθ')
  have he : run w 0 = (0,0,-(depthFactor m θ T*T^5)) := hx
  refine ⟨w,hw,hl,ht,he,?_⟩
  intro p hp
  obtain ⟨v,hv,hl',ht',he'⟩ := hh _ (mul_pos h (pow_pos hT _))
    (mul_le_of_le_one_left (pow_pos hT _).le hv) p hp
  exact ⟨v,hv,hl',by rw [duration_append,ht]; linarith only [ht'],by rw [run_append,he,he']⟩


theorem lower (hθ : 0 < θ) (hθ' : θ < 1) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ m N : ℕ, count m+4 ≤ N →
      profile (count m*T)-6*θ ≤ radius T N/T^5 := by
  filter_upwards [Two.small_pos,recovery hθ hθ'] with T hT hh m N hn
  have h₀ := (normalized hT N).1
  rcases le_total ((count m:ℝ)*T) 1 with hm|hm
  · rw [profile_zero hm]
    linarith
  obtain ⟨h₁,h₂⟩ := price_estimate hθ hθ' hm
  by_cases h : 0 < depthFactor m θ T
  · obtain ⟨w,hw,hl,_,_,hv⟩ := hh m h
    have h₃ : (1-θ)*(depthFactor m θ T*T^5) ≤ radius T N := by
      apply inradius_ge (radius_finite hT N) (mul_pos (sub_pos.mpr hθ') (mul_pos h (pow_pos hT _)))
      intro p hp
      obtain ⟨v,hv,hl',ht,he⟩ := hv p hp
      have hpos := positive_append.mpr ⟨hw,hv⟩
      refine ⟨w++v,?_,hpos,by rw [List.length_append,hl,hl']; omega,ht,(chain_iff hpos _ _).mpr he⟩
      intro hw'
      have hlen := congrArg List.length hw'
      rw [List.length_append,List.length_nil] at hlen
      omega
    rw [← mul_assoc] at h₃
    apply le_trans _ ((le_div_iff₀ (pow_pos hT _)).mpr h₃)
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hθ.le]
  linarith

theorem uniform (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      |radius T N/T^5 - profile (N*T)| < ε := by
  let θ := min (1/2) (ε/24)
  have hθ : 0 < θ := by unfold θ; positivity
  have ht : θ < 1 := by unfold θ; linarith [min_le_left (1/2:ℝ) (ε/24)]
  have h₁ : θ ≤ ε/24 := min_le_right _ _
  filter_upwards [Two.small_pos,Two.small_lt (by norm_num : (0:ℝ)<1/8),
    Two.small_lt (show 0 < ε/20 by positivity),lower hθ ht] with T hT hT' hT'' hl N
  obtain ⟨h₀,hu⟩ := normalized hT N
  refine abs_lt.mpr ⟨?_,by linarith⟩
  by_cases hn : N < 7
  · have h₂ : (N:ℝ) ≤ 7 := by exact_mod_cast hn.le
    rw [profile_zero (by linarith only [mul_le_mul_of_nonneg_right h₂ hT.le,hT'] : (N:ℝ)*T ≤ 1)]
    linarith
  let m := (N-7)/2
  have h₂ : count m+4 ≤ N := by unfold count m; omega
  have h₃ : (N:ℝ) ≤ count m+5 := by exact_mod_cast (show N ≤ count m+5 by unfold count m; omega)
  have hp := profile_shift (show 0 ≤ 5*T by positivity)
    (show (N:ℝ)*T ≤ (count m:ℝ)*T+5*T by linarith only [mul_le_mul_of_nonneg_right h₃ hT.le])
  linarith only [hp,hl m N h₂,h₁,hT'',he]

end Rank

end Switching.Four
