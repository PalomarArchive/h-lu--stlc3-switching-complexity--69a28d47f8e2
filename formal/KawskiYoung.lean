module
public import MCSSStatementBase

public import KawskiSigns

@[expose] public section

/-! A weighted cubic inequality and a monotonicity test.
The square root is differentiated only in the open half intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

lemma increasing {f : ℝ → ℝ} (ha : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    f a ≤ f b := by
  have hh : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf ?_ ?_ <;>
      rw [interior_Icc] <;> intro t ht
    · exact (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨d,hh,hp⟩ := hd t ht
    rwa [hh.deriv]
  exact hh (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha

lemma weighted_cubic (hd : 0 < d) (hl : 0 < l) (hu : 0 ≤ u) :
    6*l^5*u ≤ 2*l^3*d*u^3 + 4*l^6/Real.sqrt d := by
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have he : d = r^2 := (Real.sq_sqrt hd.le).symm
  have h := mul_nonneg (sq_nonneg (r*u-l)) (show 0 ≤ r*u+2*l by positivity)
  change _ ≤ _+4*l^6/r
  rw [he,← sub_le_iff_le_add',le_div_iff₀ hr]
  linarith only [mul_nonneg (show 0 ≤ 2*l^3 by positivity) h]

lemma young (hd : 0 < d) (hl : 0 < l) (hσ : σ^2 = 1) (he : e^2 = 1)
    (hu : 0 ≤ σ*u) (hv : v^2 ≤ B) :
    0 ≤ B + l^6 + (8*l^6*e)*(e/(2*Real.sqrt d)) +
      2*l^3*(e*v+d*u^3)*σ - 6*l^5*σ*u := by
  have hh := weighted_cubic hd hl hu
  rw [mul_pow,show σ^3 = σ by rw [pow_succ,hσ,one_mul]] at hh
  have hp := sq_nonneg (l^3+e*v*σ)
  rw [add_sq,mul_pow,mul_pow,he,hσ] at hp
  rw [show 8*l^6*e*(e/(2*Real.sqrt d)) = 4*l^6/Real.sqrt d by
    calc
      _ = 4*l^6*e^2/Real.sqrt d := by ring
      _ = _ := by rw [he,mul_one]]
  linarith only [hh,hp,hv]

end Switching.Access.Kawski
