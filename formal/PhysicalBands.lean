module
public import MCSSStatementBase

public import PhysicalLaw
public import PhysicalEmbedding

@[expose] public section

/-! A common integer budget for which a whole ball is available to
piecewise constant mixtures and the pure modes miss the negative axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι κ : Type} {V : ι → State → State} {W : κ → State → State}
    {F : Pair} {a b c : State} {T γ σ R C D x y z r h : ℝ} {N p P k : ℕ}
    {w : List (ι × ℝ)} {v : List (Weight × ℝ)}

namespace Bands



theorem bounds (hC : 0 < C) (hT : 0 < T) (γ : ℝ) :
    C ≤ (budget γ C T:ℝ)*T^γ ∧ (budget γ C T:ℝ)*T^γ < C+T^γ := by
  have hp := Real.rpow_pos_of_pos hT γ
  have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hC hp).le) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hc
  exact ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),hc⟩

theorem small_power (hγ : 0 < γ) : Tendsto (fun T : ℝ => T^γ) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuous_rpow_const hγ.le).tendsto (0:ℝ)
  rw [Real.zero_rpow hγ.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

theorem limit (hC : 0 < C) (hγ : 0 < γ) :
    Tendsto (fun T => (budget γ C T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) := by
  have hu := (small_power hγ).const_add C
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (small_pos.mono fun _ h => (bounds hC h γ).1)
    (small_pos.mono fun _ h => (bounds hC h γ).2.le)

theorem gap (hD : 0 < D) (hσ : 0 < σ) (hγ : σ < γ) :
    Tendsto (fun T => (budget σ D T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 0) := by
  have h := (limit hD hσ).mul (small_power (sub_pos.mpr hγ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [small_pos] with T hT
  rw [mul_assoc,← Real.rpow_add hT,add_sub_cancel]

theorem half_profile (hR : 0 < R) (hC : 0 < C) (hp : 2 ≤ p) :
    R/2 < radiusProfile R C p (3*C/2) := by
  rw [profile_pos_formula (by positivity),
    show C/(3*C/2) = 2/3 by field_simp]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le)
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hp
  linarith only [mul_le_mul_of_nonneg_left h hR.le,hR]

variable [DecidableEq ι]

theorem exclude (h : Law V γ P p R C) (hγ : 0 < γ) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^γ ≤ C/2 →
      ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T N := by
  obtain ⟨_,hC⟩ := h.constants
  filter_upwards [small_pos,h.miss (C/2) (by linarith) _ (limit (by positivity) hγ)]
    with T hT hl N hn z hz hreach
  have hu : N ≤ budget γ (C/2) T := by
    have he := hn.trans (bounds (show 0 < C/2 by positivity) hT γ).1
    exact_mod_cast le_of_mul_le_mul_right he (Real.rpow_pos_of_pos hT γ)
  obtain ⟨w,hne,hw,ht,hp⟩ := hreach
  exact hl z hz ⟨w,hne,hw.trans hu,ht,hp⟩

theorem fill (h : Law V γ P p R C) (hp : 2 ≤ p) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, budget γ (2*C) T ≤ N →
      euclidean (R/2*T^P) ⊆ segments V T N := by
  obtain ⟨hR,hC⟩ := h.constants
  filter_upwards [small_pos,h.recovery (3*C/2) (2*C) (R/2) (by linarith) (by linarith)
    (by positivity) (half_profile hR hC hp)] with T hT hN N hn
  exact hN N ((bounds (show 0 < 2*C by positivity) hT γ).1.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.rpow_pos_of_pos hT γ).le))

end Bands

end Switching.Physical
