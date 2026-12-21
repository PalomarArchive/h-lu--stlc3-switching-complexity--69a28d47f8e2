module
public import MCSSStatementBase

public import LowFlow
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! Local surjectivity at positive durations. The derivative is onto and a strictly positive vector in its kernel provides room for the nonlinear correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} [Fintype ι] [CompleteSpace E]

def Spans (V : Fields ι E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, L ≠ 0 → ∃ i, L (V i 0) < 0

def orthant (ι : Type) : Set (ι → ℝ) := {a | ∀ i, 0 < a i}

lemma open_orthant : IsOpen (orthant ι) := by
  rw [show orthant ι = ⋂ i, {a : ι → ℝ | 0 < a i} by ext; simp [orthant]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype ι] in
lemma convex_orthant : Convex ℝ (orthant ι) := by
  intro a ha b hb x y hx hy he i
  change 0 < x * a i + y * b i
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add]
    exact mul_pos (by linarith) (hb i)
  exact add_pos_of_pos_of_nonneg (mul_pos h (ha i)) (mul_nonneg hy (hb i).le)

lemma balance [FiniteDimensional ℝ E] (h : Spans V) (A : (ι → ℝ) →L[ℝ] E)
    (hA : ∀ a, A a = ∑ i, a i • V i 0) :
    A.range = ⊤ ∧ ∃ a ∈ orthant ι, A a = 0 := by
  classical
  let e : ι → ι → ℝ := fun i j => if j = i then 1 else 0
  have he (i : ι) : A (e i) = V i 0 := by
    rw [hA]
    simp [e,ite_smul]
  have onto : A.range = ⊤ := by
    by_contra hn
    obtain ⟨L,hl,hk⟩ := A.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    have hh : LinearMap.toContinuousLinearMap L ≠ 0 :=
      (map_ne_zero_iff _ LinearMap.toContinuousLinearMap.injective).mpr hl
    obtain ⟨i,hi⟩ := h _ hh
    exact hi.ne (LinearMap.mem_ker.mp (hk ⟨_,he i⟩))
  refine ⟨onto,?_⟩
  change (0:E) ∈ A '' orthant ι
  by_contra hn
  obtain ⟨L,hl⟩ := geometric_hahn_banach_point_open
    (convex_orthant.linear_image A.toLinearMap)
    (A.isOpenMap (LinearMap.range_eq_top.mp onto) _ open_orthant) hn
  have hp (t : ι → ℝ) (ht : t ∈ orthant ι) : 0 < L (A t) := by
    simpa using hl _ ⟨t,ht,rfl⟩
  have hne : L ≠ 0 := by
    have hh := hp (fun _ => 1) fun _ => zero_lt_one
    intro hL
    simp [hL] at hh
  obtain ⟨i,hi⟩ := h _ hne
  let g := fun t : ℝ => L (A (fun j => e i j + t))
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ : g 0 < 0 := by simpa [g,he] using hi
  obtain ⟨t,ht,hg'⟩ := tiny (small (hg.continuousAt.eventually (gt_mem_nhds hg₀)))
  exact (lt_asymm hg' (hp _ fun j => add_pos_of_nonneg_of_pos
    (by simp [e]; split <;> norm_num) ht))

lemma positive_image {G : (ι → ℝ) → E} {A : (ι → ℝ) →L[ℝ] E}
    (hg : HasStrictFDerivAt G A 0) (h₀ : G 0 = 0)
    (hr : A.range = ⊤) {a : ι → ℝ} (ha : a ∈ orthant ι) (hA : A a = 0)
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 0) : G '' (U ∩ orthant ι) ∈ 𝓝 (0:E) := by
  let B := A.nonlinearRightInverseOfSurjective hr
  let c : ℝ≥0 := B.nnNorm⁻¹/2
  have hc : 0 < c := by
    have hb : 0 < B.nnNorm := A.nonlinearRightInverseOfSurjective_nnNorm_pos hr
    exact half_pos (inv_pos.mpr hb)
  have hc' : (0:ℝ) < (B.nnNorm:ℝ)⁻¹ - c := by
    have hb : 0 < B.nnNorm := A.nonlinearRightInverseOfSurjective_nnNorm_pos hr
    simp only [c,NNReal.coe_div,NNReal.coe_inv,NNReal.coe_ofNat]
    have : (0:ℝ) < B.nnNorm := hb
    linarith [inv_pos.mpr this]
  obtain ⟨s,hs,hs'⟩ := hg.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r,hpos,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs hU)
  obtain ⟨δ,hδ,hd⟩ := tiny (P := fun d => ∀ i, d < a i)
    (eventually_all.mpr fun i => small (gt_mem_nhds (ha i)))
  let κ := ((B.nnNorm:ℝ)⁻¹ - c)*δ
  have hk : 0 < κ := mul_pos hc' hδ
  have hdv : HasDerivAt (fun t : ℝ => G (t • a)) 0 0 := by
    have hh := (hasDerivAt_id (0:ℝ)).smul_const a
    rw [one_smul] at hh
    rw [← hA]
    exact hg.hasFDerivAt.comp_hasDerivAt_of_eq _ hh (by simp)
  have hsmall := hdv.isLittleO.def (half_pos hk)
  have hsm : ∀ᶠ t in 𝓝 (0:ℝ), t*‖a‖+t*δ < r :=
    ((continuous_id.mul continuous_const).add (continuous_id.mul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using hpos))
  obtain ⟨t,ht,hm,hh⟩ := tiny (small (hsm.and hsmall))
  have hh' : ‖G (t • a)‖ ≤ κ/2 * t := by
    simpa [h₀,Real.norm_eq_abs,abs_of_pos ht] using hh
  have hb : closedBall (t • a) (t*δ) ⊆ s ∩ (U ∩ orthant ι) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    have hu : ‖x‖ ≤ r := by
      have ht' : ‖t • a‖ = t*‖a‖ := by rw [norm_smul,Real.norm_of_nonneg ht.le]
      linarith only [hm,hx,norm_le_norm_sub_add x (t • a),ht']
    obtain ⟨hx₁,hx₂⟩ := hsub (mem_closedBall_zero_iff.mpr hu)
    refine ⟨hx₁,hx₂,fun i => ?_⟩
    have hi := (norm_le_pi_norm (x - t • a) i).trans hx
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] at hi
    linarith only [(abs_le.mp hi).1,mul_lt_mul_of_pos_left (hd i) ht]
  have hball := hs'.surjOn_closedBall_of_nonlinearRightInverse B
    (mul_nonneg ht.le hδ.le) (hb.trans inter_subset_left)
  have hint : dist 0 (G (t • a)) < ((B.nnNorm:ℝ)⁻¹ - c)*(t*δ) := by
    rw [dist_zero_left]
    unfold κ at hh' hk
    linarith only [hh',mul_pos hk ht]
  exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hint))
    ((ball_subset_closedBall.trans hball).trans (image_mono (hb.trans inter_subset_right)))

end Switching.Low

