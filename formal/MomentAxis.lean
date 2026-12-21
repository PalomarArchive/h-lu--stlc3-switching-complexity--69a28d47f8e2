module
public import MCSSStatementBase

public import MomentUniform

@[expose] public section

/-! Sequence estimates in the original physical clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}


theorem Trip.count_le {w : Trip F i.allows 0 (0,0,z)}
    (hL : 0 < L) (hp : (w.pieces i:ℝ) ≤ x)
    (hx : x^i.power*L^(timePower k i) ≤ M) :
    ((w.liveCount:ℝ)*L^(gamma k i))^i.power ≤ M := by
  have hn : (w.liveCount:ℝ) ≤ x :=
    (Nat.cast_le.mpr (Trip.live_pieces i w)).trans hp
  rw [gamma_power _ _ hL]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _)
    (pow_pos hL _).le).trans hx

namespace Chart
variable (D : Chart G F) (A : Jet J)
include D

theorem sequence_axis_from (h : Key F k A.β A.d) (i : Kind) (p : NegativeWords.LocalEstimate A i)
    (hx : 0 ≤ x) (hy : x < y) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^(gamma k i) ≤ x →
      ∀ z : ℝ, z < 0 → (0,0,z) ∈ reach G i.allows T N →
        A.threshold i ≤ y ∧
        -z ≤ (radiusProfile A.depth (A.threshold i) i.power y+ε)*T^(2*k+1) := by
  have h₀ := hx.trans_lt hy
  let M := activeBudget k i y
  let B := max 0 (A.yieldRate i M)*Bstar J.ν k
  have hB : 0 ≤ B := mul_nonneg (le_max_left _ _) (Bstar_pos J.νpos k).le
  obtain ⟨ρ,δ,hρ,hδ,hc⟩ := clock_margin (B := B) k he
  filter_upwards [small_pos,D.counted J i hx hy hρ,
    small_uniform (NegativeWords.bounded_axis_from A h i p h₀ M hδ) (ρ/2)]
    with T hT h₁ h₂ N hn z hz hq
  obtain ⟨L,w,Q,hw,hl,hl',_,h₃,h₄⟩ := h₁ hn hz hq
  have hp := hw.pos
  obtain ⟨h₅,h₆⟩ := h₂ L hp hl z w hz hw.time ⟨hl',Trip.count_le hp h₃ h₄⟩
  refine ⟨le_of_not_gt fun hy' => (A.below i h₀ hy').not_ge h₅,?_⟩
  rw [← A.depth_eq i h₀]
  have hu : -z ≤ (B+δ)*L^(2*k+1) := by
    unfold B
    rw [max_eq_right h₅]
    exact (div_le_iff₀ (pow_pos hp _)).mp h₆
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl (2*k+1)) (by positivity))
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem sequence_axis (h : Key F k A.β A.d) (i : Kind)
    (hx : 0 ≤ x) (hy : x < y) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^(gamma k i) ≤ x →
      ∀ z : ℝ, z < 0 → (0,0,z) ∈ reach G i.allows T N →
        A.threshold i ≤ y ∧
        -z ≤ (radiusProfile A.depth (A.threshold i) i.power y+ε)*T^(2*k+1) :=
  D.sequence_axis_from A h i (NegativeWords.direct_estimate A i) hx hy he

theorem sequence_full_axis (h : Key F k A.β A.d) (i : Kind) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∈ allReach G i.allows T →
      -z ≤ (A.depth+ε)*T^(2*k+1) := by
  obtain ⟨ρ,δ,hρ,hδ,hc⟩ := clock_margin (B := A.d*Bstar J.ν k) k he
  filter_upwards [small_pos,D.descend J hρ,
    small_uniform (NegativeWords.unrestricted_axis J h A.βpos A.dpos i hδ) (ρ/2)]
    with T hT h₁ h₂ z hz hq
  obtain ⟨N,hn⟩ := mem_iUnion.mp hq
  obtain ⟨L,w,hw,hl,_⟩ := h₁ i.pc hz hn
  have hL := hw.pos
  have hu := (div_le_iff₀ (pow_pos hL (2*k+1))).mp (h₂ L hL hl z w hz hw.time)
  have hd := A.dpos
  have hb := Bstar_pos J.νpos k
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hl (2*k+1)) (by positivity))
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)
end Chart

theorem Chart.sequence_upper_from (D : Chart G F) (A : Jet J) (h : Key F k A.β A.d) (i : Kind) (p : NegativeWords.LocalEstimate A i) :
    SharpUpper G k i A.depth (A.threshold i) := by
  have hD := A.depth_pos
  refine ⟨hD,A.threshold_pos i,?_,?_,?_⟩
  · intro x hx h₀
    obtain ⟨y,hy,hy'⟩ := exists_between h₀
    filter_upwards [D.sequence_axis_from A h i p hx hy one_pos] with T ht N hn z hz hq
    exact hy'.not_ge (ht _ hn _ hz hq).1
  · intro x y ε hx hy he
    have hp : 0 ≤ radiusProfile A.depth (A.threshold i) i.power y := by
      rw [profile_pos_formula (hx.trans_lt hy)]
      exact mul_nonneg hD.le (le_max_left _ _)
    filter_upwards [small_pos,D.sequence_axis_from A h i p hx hy he] with T hT ht N hn
    rw [div_le_iff₀ (by positivity)]
    exact inradius_upper (radius_upper (by positivity) fun z hz hq => (ht N hn z hz hq).2)
  intro ε he
  filter_upwards [small_pos,D.sequence_full_axis A h i he] with T hT ht
  have hu := radius_upper (by positivity : 0 ≤ (A.depth+ε)*T^(2*k+1))
    (S := allReach G i.allows T) ht
  have hp := pow_pos hT (2*k+1)
  refine ⟨⟨_,hu⟩,(div_le_iff₀ hp).mpr (inradius_upper hu),?_⟩
  intro N
  have h₁ := radius_upper (by positivity : 0 ≤ (A.depth+ε)*T^(2*k+1))
    (S := reach G i.allows T N) (fun z hz hq => ht z hz (mem_iUnion.mpr ⟨N,hq⟩))
  exact ⟨⟨_,h₁⟩,(div_le_iff₀ hp).mpr (inradius_upper h₁)⟩

theorem Chart.sequence_upper (D : Chart G F) (A : Jet J) (h : Key F k A.β A.d) (i : Kind) :
    SharpUpper G k i A.depth (A.threshold i) :=
  D.sequence_upper_from A h i (NegativeWords.direct_estimate A i)

end Switching.Two
