module
public import MCSSStatementBase

public import FourProfile

@[expose] public section

/-! The same asymptotic error bound works simultaneously for all integer
budgets. Rounding the number of turns and reserving four extra pieces
costs at most five turns relative to N. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

variable {m : ℕ} {θ : ℝ}

theorem trial_depth (m : ℕ) (hT : 0 < T) (hx : 0 < x) :
    ∃ w : Word, Positive w ∧ w.length = count m+1 ∧ duration w = x*T ∧
    run w 0 = (0,0,-((x^5-x^3*(((count m:ℝ)*T)⁻¹)^2)*T^5)) := by
  have hn : 0 < (count m:ℝ) := by unfold count; positivity
  let a := x*T/(2*count m)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨trial m a 0 0,trial_positive _ ha (by positivity) (by positivity),
    trial_length ..,?_,?_⟩
  · rw [trial_duration]
    unfold a
    field_simp
    ring
  rw [trial_base]
  simp only [Prod.mk.injEq,true_and,height]
  unfold a
  field_simp
  ring

theorem lower_trial (h : Correction.Small T θ) (ht : θ < 1) (hn : count m+4 ≤ N) :
    profile (count m*T) - 5*θ - 500*T ≤ radius T N / T^5 := by
  have hp := h.pos
  have hθ := h.theta
  rcases le_total ((count m:ℝ)*T) 1 with hu|hu
  · rw [profile_zero hu]
    linarith only [(normalized hp N).1,hp,hθ]
  let a := 1-θ
  have ha : 0 < a := by unfold a; linarith
  have ha1 : a ≤ 1 := by unfold a; linarith
  let K := a^5-a^3*(((count m:ℝ)*T)⁻¹)^2
  have hk : K ≤ 1 := (sub_le_self _ (by positivity)).trans (pow_le_one₀ ha.le ha1)
  have h1 : profile (count m*T)-5*θ ≤ K := by
    have h2 := one_add_mul_le_pow (show -2 ≤ -θ by linarith) 5
    have h3 := mul_le_of_le_one_left (sq_nonneg (((count m:ℝ)*T)⁻¹)) (pow_le_one₀ ha.le ha1 (n := 3))
    rw [profile_active hu]
    unfold K
    unfold a at *
    push_cast at h2
    linarith only [h2,h3]
  have ht5 := pow_pos hp 5
  rw [le_div_iff₀ ht5]
  have h2 : (profile (count m*T)-5*θ-500*T)*T^5 ≤ K*T^5-500*T^6 := by
    linarith only [mul_le_mul_of_nonneg_right h1 ht5.le]
  apply h2.trans
  rcases le_or_gt (K*T^5-500*T^6) 0 with h0|h0
  · exact h0.trans (inradius_nonneg (radius_finite hp _))
  obtain ⟨w,hw,hl,hd,he⟩ := trial_depth m hp ha
  have h3 := mul_le_of_le_one_left ht5.le hk
  exact inradius_ge (radius_finite hp N) h0 (h.covers h3 h0 hw (by omega) hd.le he)

theorem uniform_bound (h : Correction.Small T θ) (ht : θ < 1) (hT : T ≤ 1/8) (N : ℕ) :
    profile (N*T)-5*θ-510*T ≤ radius T N/T^5 ∧ radius T N/T^5 ≤ profile (N*T) := by
  have hp := h.pos
  have hθ := h.theta
  obtain ⟨h0,h1⟩ := normalized hp N
  refine ⟨?_,h1⟩
  by_cases hn : N < 7
  · have h2 : (N:ℝ) ≤ 7 := by exact_mod_cast hn.le
    rw [profile_zero (by linarith only [mul_le_mul_of_nonneg_right h2 hp.le,hT] : (N:ℝ)*T ≤ 1)]
    linarith only [h0,hp,hθ]
  let m := (N-7)/2
  have hl : count m+4 ≤ N := by unfold count m; omega
  have hb : (N:ℝ) ≤ count m+5 := by exact_mod_cast (show N ≤ count m+5 by unfold count m; omega)
  have h2 := profile_shift (show 0 ≤ 5*T by positivity)
    (show (N:ℝ)*T ≤ (count m:ℝ)*T+5*T by linarith only [mul_le_mul_of_nonneg_right hb hp.le])
  linarith only [h2,lower_trial h ht hl]

theorem uniform_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
      |radius T N/T^5 - profile (N*T)| < ε := by
  let θ := min (1/2) (ε/20)
  have hθ : 0 < θ := by unfold θ; positivity
  have ht : θ < 1 := by unfold θ; linarith [min_le_left (1/2:ℝ) (ε/20)]
  have h1 : θ ≤ ε/20 := min_le_right _ _
  have h2 : ∀ᶠ T : ℝ in 𝓝[>] 0, T < 1/8 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8)).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ T : ℝ in 𝓝[>] 0, T < ε/1020 :=
    (eventually_lt_nhds (show 0 < ε/1020 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [Correction.eventually_small hθ ht,h2,h3] with T hT h2 h3 N
  obtain ⟨hl,hu⟩ := uniform_bound hT ht h2.le N
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Switching.Four
