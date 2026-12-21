module
public import MCSSStatementBase

public import DensityScale

@[expose] public section

/-! Leave room for integer rounding, compression, and the small time
error by taking first a slightly smaller density and then a slightly
shorter reference radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

theorem Jet.density_tune (A : Jet J) (i : Kind) (hμ : 0 < μ) (hx : x < A.gain i μ) :
    ∃ D s r δ : ℝ, 0 < D ∧ 0 < s ∧ 0 < r ∧ r < μ ∧ 0 < δ ∧
      (4/J.ν+δ)*s < 2 ∧ 2*(i.m*D)+δ < i.m*r*s^(gamma k i) ∧
      x < -(2*A.armPrice i D+δ)*s^(2*k+1) := by
  have h₀ : ∀ᶠ t in 𝓝[<] μ, 0 < t ∧ t < μ ∧ x < A.gain i t :=
    ((eventually_gt_nhds hμ).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ t in 𝓝[<] μ, t < μ from self_mem_nhdsWithin).and
        (((A.cont_gain i hμ).eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht,ht',h₁⟩ := h₀.exists
  obtain ⟨r,hr,hr'⟩ := exists_between ht'
  let D := J.armDensity i t
  have hD := J.armDensity_pos i ht
  have hm : 2*(i.m*D) < i.m*r*J.tip^(gamma k i) := by
    rw [show 2*(i.m*D) = _ from J.armDensity_count i t]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr i.mpos)
      (Real.rpow_pos_of_pos J.tip_pos _)
  have hz : x < -(2*A.armPrice i D)*J.tip^(2*k+1) :=
    h₁.trans_eq (A.tip_price i ht).symm
  have h₂ : ∀ᶠ s in 𝓝[<] J.tip, 0 < s ∧ s < J.tip ∧
      2*(i.m*D) < i.m*r*s^(gamma k i) ∧ x < -(2*A.armPrice i D)*s^(2*k+1) := by
    have hc : Continuous (fun s : ℝ => i.m*r*s^(gamma k i)) :=
      continuous_const.mul (Real.continuous_rpow_const (gamma_pos J.order i).le)
    have hd : Continuous (fun s : ℝ => -(2*A.armPrice i D)*s^(2*k+1)) := by fun_prop
    exact ((eventually_gt_nhds J.tip_pos).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ t in 𝓝[<] J.tip, t < J.tip from self_mem_nhdsWithin).and
        (((hc.continuousAt.eventually (lt_mem_nhds hm)).and
          (hd.continuousAt.eventually (lt_mem_nhds hz))).filter_mono nhdsWithin_le_nhds))
  obtain ⟨s,hs,hs',h₃,h₄⟩ := h₂.exists
  have h₅ : 4/J.ν*s < 2 :=
    (mul_lt_mul_of_pos_left hs' (div_pos (by norm_num) J.νpos)).trans_eq J.tip_time
  have h₆ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ (4/J.ν+δ)*s < 2 ∧
      2*(i.m*D)+δ < i.m*r*s^(gamma k i) ∧ x < -(2*A.armPrice i D+δ)*s^(2*k+1) := by
    have hc : Continuous (fun δ => (4/J.ν+δ)*s) := by fun_prop
    have hd : Continuous (fun δ => 2*(i.m*D)+δ) := by fun_prop
    have he : Continuous (fun δ => -(2*A.armPrice i D+δ)*s^(2*k+1)) := by fun_prop
    apply small_pos.and
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Eventually.and (hc.continuousAt.eventually (gt_mem_nhds (by simpa using h₅)))
    apply Eventually.and (hd.continuousAt.eventually (gt_mem_nhds (by simpa using h₃)))
    exact he.continuousAt.eventually (lt_mem_nhds (by simpa using h₄))
  obtain ⟨δ,h⟩ := h₆.exists
  exact ⟨D,s,r,δ,hD,hs,ht.trans hr,hr',h⟩

end Switching.Two
