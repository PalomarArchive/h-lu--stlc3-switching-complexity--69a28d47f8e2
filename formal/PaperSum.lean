module
public import MCSSStatementBase

public import PaperMesh

@[expose] public section

/-! Uniform Riemann estimates for the rounded equal-mass grids. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f X ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {a b s L K m r ν t C c ε δ : ℝ}
  {n j q k : ℕ} {i : Kind} {Φ : Plane → ℝ}


def stepSize (w : ℕ → ℝ) (j : ℕ) := w (j+1)-w j
def mid (w : ℕ → ℝ) (j : ℕ) := (w j+w (j+1))/2
def quadrature (w Z : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, stepSize w j*Z j

namespace Grid
variable (G : Grid f a b n w)
include G

theorem cell (hj : j < n) :
    Icc (w j) (w (j+1)) ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (G.lower.trans (G.in_arc _ hj.le).1) ((G.in_arc _ hj).2.trans G.upper)

theorem inside (hj : j < n) : mid w j ∈ Icc (w j) (w (j+1)) := by
  unfold mid
  exact ⟨by linarith [G.ordered _ hj],by linarith [G.ordered _ hj]⟩

theorem positive (hj : j < n) : 0 < stepSize w j := sub_pos.mpr (G.ordered j hj)

theorem total : ∑ j ∈ Finset.range n, stepSize w j = b-a := by
  rw [show stepSize w = fun j => w (j+1)-w j from rfl,Finset.sum_range_sub,G.first,G.last]

theorem compare {Z : ℕ → ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (hz : ∀ j, j < n → ∀ t ∈ Icc (w j) (w (j+1)), |Z j-v t| ≤ ε) :
    |quadrature w Z n-(∫ t in a..b, v t)| ≤ ε*(b-a) := by
  have hi (j : ℕ) (hj : j < n) : IntervalIntegrable v volume (w j) (w (j+1)) :=
    (hv.mono (G.cell hj)).intervalIntegrable_of_Icc (G.ordered j hj).le
  have hh := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [G.first,G.last] at hh
  rw [quadrature,← hh,← Finset.sum_sub_distrib,← G.total,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h₀ : ∀ t ∈ uIoc (w j) (w (j+1)), ‖Z j-v t‖ ≤ ε := by
    rw [uIoc_of_le (G.ordered j hj').le]
    exact fun t ht => hz j hj' t (Ioc_subset_Icc_self ht)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const h₀
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi j hj'),
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
    abs_of_pos (show 0 < w (j+1)-w j from G.positive hj')] at h
  exact h
end Grid

theorem uniform_test {v : ℝ → Plane} (hv : ContinuousOn v (Icc 0 1)) (hΦ : Continuous Φ)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Plane, ‖p-v t‖ ≤ δ → |Φ p-Φ (v t)| ≤ ε := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hc := (isCompact_closedBall (0:Plane) (R+1)).uniformContinuousOn_of_continuous hΦ.continuousOn
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  refine ⟨min 1 (d/2),by positivity,?_⟩
  intro t ht p hp
  have h₁ := hR t ht
  have h₂ : ‖p‖ ≤ R+1 := by
    have h₃ := norm_add_le (p-v t) (v t)
    rw [sub_add_cancel] at h₃
    linarith only [h₃,h₁,(le_min_iff.mp hp).1]
  have h₃ : dist p (v t) < d := by
    rw [dist_eq_norm]
    exact (le_min_iff.mp hp).2.trans_lt (half_lt_self hd)
  simpa only [Real.dist_eq] using (h p (mem_closedBall_zero_iff.mpr h₂) (v t)
    (mem_closedBall_zero_iff.mpr (h₁.trans (le_add_of_nonneg_right zero_le_one))) h₃).le

end Switching.Two.Paper
