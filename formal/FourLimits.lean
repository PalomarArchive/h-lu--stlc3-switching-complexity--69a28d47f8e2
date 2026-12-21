module
public import MCSSStatementBase

public import FourUniform

@[expose] public section

/-! Appendix A, last paragraph. These statements include the zero and
infinite endpoint conventions. No regularity of the budget function is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

theorem profile_formula {x : ℝ} (hx : 0 < x) :
    profile x = max 0 (1-1/x^2) := by
  rcases le_total x 1 with h|h
  · rw [profile_zero h,max_eq_left]
    exact sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_one₀ hx.le h (n := 2)))
  rw [profile_active h,one_div,← inv_pow,max_eq_right]
  exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))

theorem profile_infinite : Tendsto profile atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => 1-(x⁻¹)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (profile_active hx).symm

theorem radius_transfer (n : ℝ → ℕ) {z : ℝ}
    (h : Tendsto (fun T : ℝ => profile (n T*T)) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun T => radius T (n T)/T^5) (𝓝[>] 0) (𝓝 z) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  have hh := half_pos hε
  filter_upwards [uniform_limit _ hh,h _ hh] with T h1 h2
  have h3 := h1 (n T)
  rw [← Real.dist_eq] at h3
  exact (dist_triangle _ (profile (n T*T)) _).trans_lt
    ((add_lt_add h3 h2).trans_eq (add_halves ε))

theorem finite_law (n : ℝ → ℕ) {z : ℝ}
    (h : Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun T => radius T (n T)/T^5) (𝓝[>] 0) (𝓝 (profile z)) :=
  radius_transfer n (profile_continuous.continuousAt.tendsto.comp h)

theorem positive_law (n : ℝ → ℕ) {z : ℝ} (hz : 0 < z)
    (h : Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun T => radius T (n T)/T^5) (𝓝[>] 0) (𝓝 (max 0 (1-1/z^2))) := by
  rw [← profile_formula hz]
  exact finite_law n h

theorem zero_law (n : ℝ → ℕ)
    (h : Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => radius T (n T)/T^5) (𝓝[>] 0) (𝓝 0) := by
  simpa only [profile_zero (by norm_num : (0:ℝ) ≤ 1)] using finite_law n h

theorem infinite_law (n : ℝ → ℕ)
    (h : Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) atTop) :
    Tendsto (fun T => radius T (n T)/T^5) (𝓝[>] 0) (𝓝 1) :=
  radius_transfer n (profile_infinite.comp h)

theorem unrestricted_law :
    Tendsto (fun T => fullRadius T/T^5) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := half_pos hε
  obtain ⟨A,hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp profile_infinite _ hh)
  have hp : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  filter_upwards [uniform_limit _ hh,hp] with T hw hT
  obtain ⟨N,hN⟩ := exists_nat_gt (A/T)
  have ha := hA _ ((div_lt_iff₀ hT).mp hN).le
  rw [Real.dist_eq,abs_lt] at ha
  have hb := abs_lt.mp (hw N)
  have h1 := unrestricted_upper hT
  have h2 : fullRadius T/T^5 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul]; exact inradius_upper h1)
  have h3 : radius T N/T^5 ≤ fullRadius T/T^5 := div_le_div_of_nonneg_right
    (inradius_mono ⟨_,h1⟩ (subset_iUnion _ N)).2 (by positivity)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [ha.1,hb.1,h3],by linarith only [h2,hε]⟩

#print axioms uniform_limit
#print axioms positive_law
#print axioms zero_law
#print axioms infinite_law
#print axioms unrestricted_law

end Switching.Four
