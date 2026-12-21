module
public import MCSSStatementBase

public import AttainNormalize

@[expose] public section

/-! Keep a strict reserve for the near-identity clock, the three closing
pieces and the loss of a small fraction in the final ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


theorem Jet.recovery_tune (A : Jet J) (i : Kind)
    (hx : A.threshold i < x) (hy : x < y)
    (hr : r < radiusProfile A.depth (A.threshold i) i.power x) :
    ∃ s δ : ℝ, 0 < s ∧ 0 < δ ∧ δ < 1 ∧
      (1+δ)*((4/J.ν+δ)*s+δ) < 1 ∧
      2*(i.m*J.density i x)+δ+3*δ < y*s^(gamma k i) ∧
      r < (1-δ)*(-(2*A.armPrice i (J.density i x)+δ)*s^(2*k+1)) := by
  let m := 2*(i.m*J.density i x)
  let Z := 2*A.armPrice i (J.density i x)
  have hm : m < y*J.nominal^(gamma k i) := by
    rw [show m = _ from J.density_count i x]
    exact mul_lt_mul_of_pos_right hy (Real.rpow_pos_of_pos J.nominal_pos _)
  have hz : r < -Z*J.nominal^(2*k+1) := hr.trans_eq (A.price_scale i hx).symm
  have h₁ : ∀ᶠ s in 𝓝[<] J.nominal, 0 < s ∧ s < J.nominal ∧
      m < y*s^(gamma k i) ∧ r < -Z*s^(2*k+1) := by
    have hc : Continuous (fun s : ℝ => y*s^(gamma k i)) :=
      continuous_const.mul (Real.continuous_rpow_const (gamma_pos J.order i).le)
    have hd : Continuous (fun s : ℝ => -Z*s^(2*k+1)) := by fun_prop
    exact ((eventually_gt_nhds J.nominal_pos).filter_mono nhdsWithin_le_nhds).and ((show ∀ᶠ s in 𝓝[<] J.nominal, s < J.nominal from self_mem_nhdsWithin).and
      (((hc.continuousAt.eventually (lt_mem_nhds hm)).and
        (hd.continuousAt.eventually (lt_mem_nhds hz))).filter_mono nhdsWithin_le_nhds))
  obtain ⟨s,hs,hst,hsm,hsz⟩ := h₁.exists
  have ht : 4/J.ν*s < 1 :=
    (mul_lt_mul_of_pos_left hst (div_pos (by norm_num) J.νpos)).trans_eq J.nominal_time
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧
      (1+δ)*((4/J.ν+δ)*s+δ) < 1 ∧ m+δ+3*δ < y*s^(gamma k i) ∧
      r < (1-δ)*(-(Z+δ)*s^(2*k+1)) := by
    have hc : Continuous (fun δ => (1+δ)*((4/J.ν+δ)*s+δ)) := by fun_prop
    have hd : Continuous (fun δ : ℝ => m+δ+3*δ) := by fun_prop
    have hg : Continuous (fun δ : ℝ => (1-δ)*(-(Z+δ)*s^(2*k+1))) := by fun_prop
    apply small_pos.and
    apply (small_lt one_pos).and
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Eventually.and (hc.continuousAt.eventually (gt_mem_nhds (by simpa using ht)))
    apply Eventually.and (hd.continuousAt.eventually (gt_mem_nhds (by simpa using hsm)))
    exact hg.continuousAt.eventually (lt_mem_nhds (by simpa using hsz))
  obtain ⟨δ,hδ,h⟩ := h₂.exists
  exact ⟨s,δ,hs,hδ,h⟩

end Switching.Two
