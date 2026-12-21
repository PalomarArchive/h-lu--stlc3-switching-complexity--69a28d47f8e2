module
public import MCSSStatementBase

public import MixedLimit

@[expose] public section

/-! Exact threshold, the previous integer budget, the effect of
halving physical time, and a power-law ball with coefficient one. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {F : Pair} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}

theorem Law.eventually_positive (h : Law V γ P p R C) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < minimum V T := by
  filter_upwards [h.switches.eventually_const_lt h.constants.2] with T ht
  by_contra! h₀
  simp [Nat.eq_zero_of_le_zero h₀] at ht

theorem Law.previous (h : Law V γ P p R C) (hγ : 0 < γ) :
    Tendsto (fun T => ((minimum V T-1:ℕ):ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) := by
  have ht := h.switches.sub (Bands.small_power hγ)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.eventually_positive] with T hT
  rw [Nat.cast_pred hT,sub_mul,one_mul]

theorem Law.threshold (h : Law V γ P p R C) (hγ : 0 < γ) :
    Tendsto (fun T => (minimum V T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun T => ((minimum V T-1:ℕ):ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun T => radius V T (minimum V T)/T^P) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun T => radius V T (minimum V T-1)/T^P) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      (0:State) ∈ interior (reach V T (minimum V T)) ∧ 0 < radius V T (minimum V T) ∧
      (0:State) ∉ interior (reach V T (minimum V T-1)) ∧ radius V T (minimum V T-1) = 0 := by
  have hh := h.finite _ _ h.switches
  have hp := h.finite _ _ (h.previous hγ)
  rw [profile_below le_rfl] at hh hp
  refine ⟨h.switches,h.previous hγ,hh,hp,?_⟩
  filter_upwards [h.balls,h.eventually_positive,h.locally_bounded,small_pos] with T hb hn hd hT
  have hlt : minimum V T - 1 < minimum V T := by omega
  have hw := (inradius_mono hd (allowed_sub (V := V) (T := T)
    ((minimum V T-1 : ℕ) : WithTop ℕ))).1
  exact ⟨(h.exact T hT _).mpr le_rfl,(hb.2 _).2.mpr le_rfl,
    fun he => hlt.not_ge ((h.exact T hT _).mp he),
    le_antisymm (le_of_not_gt fun he => hlt.not_ge ((hb.2 _).2.mp he)) (inradius_nonneg hw)⟩

theorem Law.halving (h : Law V γ P p R C) :
    Tendsto (fun T => (minimum V (T/2):ℝ)/(minimum V T:ℝ)) (𝓝[>] 0) (𝓝 ((2:ℝ)^γ)) := by
  have ht : Tendsto (fun T : ℝ => T/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun T hp => half_pos hp⟩
    simpa using (((continuous_id'.div_const (2:ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have hb := ((h.switches.comp ht).div h.switches h.constants.2.ne').mul_const ((2:ℝ)^γ)
  rw [div_self h.constants.2.ne',one_mul] at hb
  apply hb.congr'
  filter_upwards [small_pos,h.eventually_positive] with T hT hn
  simp only [Pi.div_apply,Function.comp_apply,Real.div_rpow hT.le zero_le_two]
  have hh := Real.rpow_pos_of_pos hT γ
  have hh' := Real.rpow_pos_of_pos zero_lt_two γ
  field_simp

theorem Law.power_ball (h : Law V γ P p R C) (hp : 2 ≤ p) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), T^(P+1) ≤ R/2*T^P ∧
      euclidean (T^(P+1)) ⊆ reach V T (Bands.budget γ (2*C) T) := by
  filter_upwards [small_pos,small_lt (half_pos h.constants.1),Bands.fill h hp] with T hT ht hh
  have ha : T^(P+1) ≤ R/2*T^P := by
    rw [pow_succ',mul_le_mul_iff_left₀ (pow_pos hT _)]
    exact ht.le
  rw [h.system.count]
  exact ⟨ha,fun q hq => hh _ le_rfl (lt_of_lt_of_le hq
    (pow_le_pow_left₀ (pow_pos hT _).le ha 2))⟩

def HalfLaw (F : Pair) : Prop :=
  Tendsto (fun T => (minimum F (T/2):ℝ)/(minimum F T:ℝ)) (𝓝[>] 0) (𝓝 4) ∧
  Tendsto (fun T => (minimum (blend F) (T/2):ℝ)/(minimum (blend F) T:ℝ))
    (𝓝[>] 0) (𝓝 (Real.sqrt 2))

theorem half_pair {D : ℝ}
    (h : Law F 2 P 2 R C ∧ Law (blend F) (1/2) P 4 R D) : HalfLaw F := by
  constructor
  · simpa only [Real.rpow_two,show (2:ℝ)^2 = 4 by norm_num] using h.1.halving
  rw [Real.sqrt_eq_rpow]
  exact h.2.halving

theorem half_affine : HalfLaw Affine.fields := half_pair affine_law
theorem half_quadratic : HalfLaw Quadratic.fields := half_pair quadratic_law

end Switching.Physical
