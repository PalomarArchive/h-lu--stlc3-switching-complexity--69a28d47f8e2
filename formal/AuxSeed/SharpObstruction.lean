module

public import AuxSeed.SharpBudget

@[expose] public section

/-! The switch obstruction and the upper half of the radius profile.
At zero the power quotient is not evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}


def radiusProfile (r c : ℝ) (p : ℕ) (x : ℝ) :=
  if x ≤ 0 then 0 else r * max 0 (1-(c/x)^p)

theorem profile_pos_formula {r c : ℝ} {p : ℕ} (hx : 0 < x) :
    radiusProfile r c p x = r*max 0 (1-(c/x)^p) := ite_eq_right hx.not_ge

theorem profile_below {r c : ℝ} {p : ℕ} (h : x ≤ c) :
    radiusProfile r c p x = 0 := by
  rcases le_or_gt x 0 with hx|hx
  · simp [radiusProfile,hx]
  · have ht : 1 ≤ c/x := (one_le_div hx).mpr h
    rw [profile_pos_formula hx,max_eq_left (sub_nonpos.mpr (one_le_pow₀ ht)),mul_zero]

theorem profile_cont {r c : ℝ} {p : ℕ} (hc : 0 < c) :
    Continuous (radiusProfile r c p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x c with hx|hx
  · exact continuousAt_const.congr (eventually_of_mem (gt_mem_nhds hx)
      (fun y hy => (profile_below (show y ≤ c from le_of_lt hy)).symm))
  · have hp := hc.trans_le hx
    have h : ContinuousAt (fun x => r*max 0 (1-(c/x)^p)) x := by
      fun_prop (disch := exact hp.ne')
    exact h.congr (eventually_of_mem (lt_mem_nhds hp)
      (fun y hy => (profile_pos_formula (show 0 < y from hy)).symm))

namespace Jet
variable (A : Jet J)

theorem yield_eq (i : Kind) (hy : 0 < y) :
    A.yieldRate i (activeBudget k i y) =
      A.d*(1-(A.threshold i/y)^i.power) := by
  have h₁ := A.dpos
  have h₂ := Bstar_pos J.νpos k
  have h₃ := i.mpos
  rw [yieldRate,div_pow,A.threshold_pow,criticalPower,activeBudget]
  field_simp

theorem below (i : Kind) (hy : 0 < y) (h : y < A.threshold i) :
    A.yieldRate i (activeBudget k i y) < 0 := by
  rw [A.yield_eq i hy]
  exact mul_neg_of_pos_of_neg A.dpos (sub_neg.mpr
    (one_lt_pow₀ ((one_lt_div hy).mpr h) (kind_pos i).ne'))

theorem depth_eq (i : Kind) (hy : 0 < y) :
    max 0 (A.yieldRate i (activeBudget k i y))*Bstar J.ν k/2^(2*k+1) =
      radiusProfile A.depth (A.threshold i) i.power y := by
  rw [A.yield_eq i hy,profile_pos_formula hy]
  have hd (x : ℝ) : max 0 (A.d*x) = A.d*max 0 x := by
    rw [mul_max_of_nonneg _ _ A.dpos.le,mul_zero]
  rw [hd,depth,Rstar]
  ring

theorem normalized_upper (i : Kind) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.pieces i:ℝ) ≤ Q →
      Q^i.power*L^(timePower k i) ≤ M →
      -z/L^(2*k+1) ≤ max 0 (A.yieldRate i M)*Bstar J.ν k+ε := by
  let r := max 0 (A.yieldRate i M)
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : A.yieldRate i M ≤ r := le_max_right _ _
  let δ := ε/(1+r)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ*(1+r) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [A.yield_bound i hM hd,J.moments i hd] with L hb hm z w hw Q hQ hn hB
  apply (hb hw Q hQ hn hB).trans
  change _ ≤ r*Bstar J.ν k+ε
  linarith only [hδ,mul_le_mul_of_nonneg_left (hm hw).1 hr,
    mul_le_mul_of_nonneg_right hr' hw.normB.1]
end Jet

namespace Chart
variable (D : Chart G F) (A : Jet J)
include D

theorem subcritical (i : Kind) (hx : 0 ≤ x) (h : x < A.threshold i) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^(gamma k i) ≤ x →
      ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach G i.allows T N := by
  obtain ⟨y,hy,hy'⟩ := exists_between h
  have hp := hx.trans_lt hy
  obtain ⟨δ,hδ,hb⟩ := J.noncollapse i hp
  have hr := A.below i hp hy'
  let M := activeBudget k i y
  have hM := activeBudget_pos k i hp
  have hε : 0 < -A.yieldRate i M*δ := mul_pos (neg_pos.mpr hr) hδ
  filter_upwards [D.counted J i hx hy (by norm_num : (1:ℝ)<2),
    small_uniform (A.yield_bound i hM hε) (2/2)]
    with T hT hL N hn z hz hq
  obtain ⟨L,w,Q,hw,ht,hl,hQ,h₁,h₂⟩ := hT hn hz hq
  have hpL := hw.pos
  have h₃ : δ ≤ w.normB k L := (le_div_iff₀ (by positivity)).mpr (hb hw hl)
  have h₄ := hL L hpL ht hw Q hQ h₁ h₂
  have h₅ := div_pos (neg_pos.mpr hz) (pow_pos hpL (2*k+1))
  unfold M at h₄
  linarith only [h₄,h₅,mul_le_mul_of_nonpos_left h₃ hr.le]

theorem budget_upper (i : Kind) (hx : 0 ≤ x) (hy : x < y) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^(gamma k i) ≤ x →
      radius G i.allows T N/T^(2*k+1) ≤ radiusProfile A.depth (A.threshold i) i.power y+ε := by
  have h₀ := hx.trans_lt hy
  let B := max 0 (A.yieldRate i (activeBudget k i y))*Bstar J.ν k
  have hB : 0 ≤ B := mul_nonneg (le_max_left _ _) (Bstar_pos J.νpos k).le
  obtain ⟨ρ,δ,hρ,hδ,h⟩ := clock_margin (B := B) k he
  have hρ' : 0 < ρ := by linarith
  filter_upwards [small_pos,D.counted J i hx hy hρ,small_uniform
    (A.normalized_upper i (activeBudget_pos k i h₀) hδ) (ρ/2)]
    with T hT h₁ h₂ N hn
  rw [← A.depth_eq i h₀]
  change radius G i.allows T N/T^(2*k+1) ≤ B/2^(2*k+1)+ε
  rw [div_le_iff₀ (by positivity)]
  apply inradius_upper
  apply radius_upper (by positivity)
  intro z hz hq
  obtain ⟨L,w,Q,hw,hl,_,hQ,h₃,h₄⟩ := h₁ hn hz hq
  have hp := hw.pos
  have h₅ : -z ≤ (B+δ)*L^(2*k+1) :=
    (div_le_iff₀ (by positivity)).mp (h₂ L hp hl hw Q hQ h₃ h₄)
  apply h₅.trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl (2*k+1)) (by positivity))
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)
end Chart

end ProofSeedSwitching.Two
