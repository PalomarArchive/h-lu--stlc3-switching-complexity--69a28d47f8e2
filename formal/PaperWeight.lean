module
public import MCSSStatementBase

public import PaperActive

@[expose] public section

/-! Local exponential integrating factors in active time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
open MeasureTheory
variable {b h s t x e y u r K L : ℝ} {X E : ℝ → ℝ} {p : Plane}

variable {A : ℝ → ℝ}

def weight (A : ℝ → ℝ) (s : ℝ) := Real.exp (-(∫ t in (0:ℝ)..s, A t))

@[simp] theorem weight_zero (A : ℝ → ℝ) : weight A 0 = 1 := by simp [weight]

theorem weight_pos (A : ℝ → ℝ) (s : ℝ) : 0 < weight A s := Real.exp_pos _

theorem weight_cont (hp : 0 < h) (ha : ContinuousOn A (Icc 0 h)) :
    ContinuousOn (weight A) (Icc 0 h) := by
  have hi := ha.integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le hp.le] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hp.le] at hc
  exact Real.continuous_exp.comp_continuousOn hc.neg

theorem weight_deriv (ha : ContinuousOn A (Icc 0 h)) (hs : s ∈ Ioo 0 h) :
    HasDerivAt (weight A) (weight A s*(-A s)) s := by
  have hi := (ha.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc
    (μ := volume) hs.1.le
  have hm := (ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo s hs
  have hc := ha.continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hc).neg.exp

theorem weight_bound (hk : 0 < K) (hs : s ∈ Icc 0 h) (hh : h ≤ 1/K)
    (ha : ∀ t ∈ Icc 0 h, |A t| ≤ K) : |weight A s-1| ≤ 2*K*s := by
  have hi : |-(∫ t in (0:ℝ)..s, A t)| ≤ K*s := by
    have h₁ : ∀ t ∈ uIoc (0:ℝ) s, ‖A t‖ ≤ K := by
      rw [uIoc_of_le hs.1]
      exact fun t ht => ha t ⟨ht.1.le,ht.2.trans hs.2⟩
    rw [abs_neg]
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const h₁
  have h₁ : K*s ≤ 1 := (mul_comm _ _).trans_le ((le_div_iff₀ hk).mp (hs.2.trans hh))
  exact (Real.abs_exp_sub_one_le (hi.trans h₁)).trans
    ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)

def alongCoeff (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (s : ℝ) :=
  coefficient g ψ (X s,E s)

def weightedError (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (s : ℝ) :=
  weight (alongCoeff g ψ X E) s*E s

def weightedRate (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (b s : ℝ) :=
  weight (alongCoeff g ψ X E) s * deriv ψ (X s) * (velocity g ψ (X s)-b)

end Switching.Two.Paper
