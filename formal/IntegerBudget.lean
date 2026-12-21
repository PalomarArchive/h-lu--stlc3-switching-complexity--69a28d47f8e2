module
public import MCSSStatementBase

public import MCSSLaws

@[expose] public section

/-! The two integer tests in the last paragraph of Section 5.
Only the axis obstruction and the supercritical ball conclusion are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {γ R C δ : ℝ} {p P : ℕ}

theorem floor_limit (hc : 0 < C) (hg : 0 < γ) :
    Tendsto (fun T : ℝ => (⌊C*T^(-γ)⌋₊:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) := by
  have hl := (Bands.small_power hg).const_sub C
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [small_pos] with T ht
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos ht γ)).mp (Nat.lt_floor_add_one (C/T^γ))
    linarith
  filter_upwards [small_pos] with T ht
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht γ)).mp (Nat.floor_le (by positivity))

theorem Law.integer_tests (h : Law V γ P p R C) (hg : 0 < γ) (hp : 0 < p)
    (hd : 0 < δ) (hd' : δ < C) :
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      (∀ z < (0:ℝ), (0,0,z) ∉ reach V T ⌊(C-δ)*T^(-γ)⌋₊) ∧
      (0:State) ∈ interior (reach V T ⌈(C+δ)*T^(-γ)⌉₊) ∧
      ⌊(C-δ)*T^(-γ)⌋₊ < minimum V T ∧ minimum V T ≤ ⌈(C+δ)*T^(-γ)⌉₊ := by
  have hu := h.finite _ _ (Bands.limit (add_pos h.constants.2 hd) hg)
  have hv := profile_positive h.constants.1 h.constants.2 hp (show C < C+δ by linarith)
  filter_upwards [h.miss _ (sub_lt_self _ hd) _ (floor_limit (sub_pos.mpr hd') hg),
    hu.eventually_const_lt hv,h.balls,small_pos] with T hl h' hb ht
  rw [lt_div_iff₀ (pow_pos ht _),zero_mul] at h'
  have h₁ := (hb.2 _).2.mp h'
  have he : ⌈(C+δ)*T^(-γ)⌉₊ = Bands.budget γ (C+δ) T := by
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv]; rfl
  rw [he]
  refine ⟨hl,(h.exact _ ht _).mpr h₁,lt_of_not_ge ?_,h₁⟩
  intro h₂
  obtain ⟨z,hz,hz'⟩ := interior_axis ((h.exact T ht _).mpr h₂)
  exact hl z hz hz'

end Switching.Physical
