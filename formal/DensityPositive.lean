module
public import MCSSStatementBase

public import DensityRealization

@[expose] public section

/-! Strictly positive approximating densities of the paper. -/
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

open MeasureTheory
open scoped NNReal

namespace Kind
variable (i : Kind)

def shifted (ν δ t : ℝ) := (tent ν t+δ)^i.α
def total (ν δ : ℝ) := ∫ t in (0:ℝ)..1, i.shifted ν δ t
def normalized (ν δ t : ℝ) := i.shifted ν δ t / i.total ν δ

theorem shifted_cont (ν δ : ℝ) : Continuous (i.shifted ν δ) :=
  (Real.continuous_rpow_const i.αpos.le).comp ((cont_tent ν).add continuous_const)

theorem total_bounds (hν : 0 < ν) (hδ : 0 < δ) :
    Astar ν i ≤ i.total ν δ ∧ i.total ν δ ≤ Astar ν i + δ^i.α := by
  have ha : Continuous (fun t => (tent ν t)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (cont_tent ν)
  have h₁ := ha.intervalIntegrable (μ := volume) 0 1
  have h₂ := (i.shifted_cont ν δ).intervalIntegrable (μ := volume) 0 1
  have h₃ := (intervalIntegrable_const (a := (0:ℝ)) (b := 1) (μ := volume) (c := δ^i.α))
  rw [← i.tent_low hν]
  constructor
  · exact intervalIntegral.integral_mono_on zero_le_one h₁ h₂
      (fun t ht => Real.rpow_le_rpow (tent_nonneg hν.le ht) (le_add_of_nonneg_right hδ.le)
        i.αpos.le)
  have h := intervalIntegral.integral_mono_on zero_le_one h₂ (h₁.add h₃)
    (fun t ht => Real.rpow_add_le_add_rpow (tent_nonneg hν.le ht) hδ.le i.αpos.le i.αle)
  rw [intervalIntegral.integral_add h₁ h₃,intervalIntegral.integral_const,
    sub_zero,one_smul] at h
  exact h

theorem total_pos (hν : 0 < ν) (hδ : 0 < δ) : 0 < i.total ν δ :=
  (Astar_pos hν i).trans_le (i.total_bounds hν hδ).1

theorem normalized_density (hν : 0 < ν) (hδ : 0 < δ) : Density (i.normalized ν δ) := by
  refine ⟨((i.shifted_cont ν δ).div_const _).continuousOn,?_,?_⟩
  · intro t ht
    exact div_pos (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos
      (tent_nonneg hν.le ht) hδ) _) (i.total_pos hν hδ)
  unfold normalized
  rw [intervalIntegral.integral_div]
  exact div_self (i.total_pos hν hδ).ne'

theorem shifted_lip (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ K, LipschitzOnWith K (i.shifted ν δ) (Icc 0 1) := by
  have hf : LipschitzWith 1 (fun t : ℝ => t) := by
    apply LipschitzWith.of_dist_le_mul; simp
  have hg : LipschitzWith 1 (fun t : ℝ => 1-t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_left,abs_sub_comm]
  have hh := hf.min hg
  rw [max_self] at hh
  have ht : LipschitzWith ⟨ν,hν.le⟩ (fun t : ℝ => tent ν t+δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hj := hh.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hj
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub,tent,tent,← mul_sub,
      abs_mul,abs_of_pos hν]
    exact mul_le_mul_of_nonneg_left hj hν.le
  let K : ℝ≥0 := ⟨i.α*δ^(i.α-1),mul_nonneg i.αpos.le (Real.rpow_nonneg hδ.le _)⟩
  have hd : ∀ x ∈ Ici δ, HasDerivAt (fun x : ℝ => x^i.α) (i.α*x^(i.α-1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (hδ.trans_le hx).ne')
  have hk : LipschitzOnWith K (fun x : ℝ => x^i.α) (Ici δ) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => (hd x hx).differentiableAt) _ (convex_Ici _)
    intro x hx
    rw [(hd x hx).deriv,← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg i.αpos.le (Real.rpow_nonneg (hδ.trans_le hx).le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hx (sub_nonpos.mpr i.αle))
      i.αpos.le
  exact ⟨_,hk.comp ht.lipschitzOnWith
    (fun t ht => le_add_of_nonneg_left (tent_nonneg hν.le ht))⟩

theorem normalized_lip (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ K, LipschitzOnWith K (i.normalized ν δ) (Icc 0 1) := by
  obtain ⟨K,hK⟩ := i.shifted_lip hν hδ
  have ht := i.total_pos hν hδ
  refine ⟨⟨(K:ℝ)/i.total ν δ,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hh := hK.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hh
  rw [Real.dist_eq,normalized,normalized,← sub_div,abs_div,abs_of_pos ht]
  change _ ≤ (K:ℝ)/i.total ν δ * dist x y
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh ht.le
end Kind

end Switching.Two
