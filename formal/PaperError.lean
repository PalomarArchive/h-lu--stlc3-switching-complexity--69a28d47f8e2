module
public import MCSSStatementBase

public import PaperTaylor
public import RelativeModel

@[expose] public section

/-! Pointwise version of the vertical estimate in §2. The right side
carries the active weight even for the highest-order term. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


theorem Data.vertical_bound (D : Data g H ψ k c ν ν₁ β d)
    (h : AnalyticAt ℝ (Function.uncurry H) 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ q in 𝓝 (0:Plane),
      |H q.1 (ψ q.1+q.2)-(β*q.2^2-d*|q.1|^(2*k))| ≤
        K*‖q‖*(q.2^2+|q.1|^(2*k)) := by
  obtain ⟨A,B,C,hA,hB,hC,ha,hc,he⟩ := D.decompose h
  obtain ⟨a,ha',h₁⟩ := near_linear (f := fun q => A q.1+d)
    ((hA.contDiffAt.comp (0:Plane) contDiffAt_fst).add contDiffAt_const) (by simp [ha])
  obtain ⟨b,hb',h₂⟩ := near_linear (f := fun q => q.1*B q.1)
    (contDiffAt_fst.mul (hB.contDiffAt.comp (0:Plane) contDiffAt_fst)) (by simp)
  obtain ⟨e,he',h₃⟩ := near_linear (f := fun q => C q-β)
    (hC.contDiffAt.sub contDiffAt_const) (by simp [hc])
  refine ⟨1+a+b+e,by linarith,?_⟩
  filter_upwards [he,h₁,h₂,h₃] with q hq h₁ h₂ h₃
  have hp : q.1^(2*k) = |q.1|^(2*k) := by rw [pow_mul,pow_mul,sq_abs]
  have hh : (|q.1|^k)^2 = |q.1|^(2*k) := by rw [← pow_mul,mul_comm k]
  have hm : |q.1|^k*|q.2| ≤ q.2^2+|q.1|^(2*k) := by
    nlinarith only [sq_nonneg (|q.1|^k-|q.2|),hh,sq_abs q.2,
      sq_nonneg q.2,pow_nonneg (abs_nonneg q.1) (2*k)]
  have h₄ : |q.1|^(2*k) ≤ q.2^2+|q.1|^(2*k) := le_add_of_nonneg_left (sq_nonneg _)
  have h₅ : q.2^2 ≤ q.2^2+|q.1|^(2*k) :=
    le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  have heq : H q.1 (ψ q.1+q.2)-(β*q.2^2-d*|q.1|^(2*k)) =
      (A q.1+d)*|q.1|^(2*k) + (q.1*B q.1)*(q.1^k*q.2) + (C q-β)*q.2^2 := by
    rw [hq,hp,pow_succ q.1 k]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (le_trans (add_le_add_left (abs_add_le _ _) _) ?_)
  rw [abs_mul,abs_of_nonneg (pow_nonneg (abs_nonneg q.1) (2*k)),abs_mul (q.1*B q.1),
    abs_mul (q.1^k),abs_pow,abs_mul (C q-β),abs_of_nonneg (sq_nonneg q.2)]
  have h₆ := mul_le_mul h₁ h₄ (by positivity) (by positivity)
  have h₇ := mul_le_mul h₂ hm (by positivity) (by positivity)
  have h₈ := mul_le_mul h₃ h₅ (by positivity) (by positivity)
  linarith only [h₆,h₇,h₈,show 0 ≤ ‖q‖*(q.2^2+|q.1|^(2*k)) by positivity]


theorem Normal.weighted (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ q in 𝓝 (0:Plane), ∀ u, PC u →
      |(act (centered M ψ) u (q.1,q.2,0)).2.2-wt u*(β*q.2^2-d*|q.1|^(2*k))| ≤
        K*‖q‖*wt u*(q.2^2+|q.1|^(2*k)) := by
  obtain ⟨K,hK,hk⟩ := D.vertical_bound N.vertical
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,N.plane_rates D] with q hq hh u hu
  have hp := (wt_mem hu).1
  rw [hh]
  change |wt u*H q.1 (ψ q.1+q.2)-wt u*(β*q.2^2-d*|q.1|^(2*k))| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left hq hp).trans_eq (by ring)

theorem Normal.relative (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    Relative (centered M ψ) k β d := by
  obtain ⟨K,hK,hk⟩ := N.weighted D
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with q hq u hu
  apply (hq u hu).trans
  rw [mul_assoc (K*‖q‖),mul_add (wt u)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _))
  exact (add_le_add_right (mul_le_of_le_one_left
    (pow_nonneg (abs_nonneg _) _) (wt_mem hu).2) _).trans
      (le_add_of_nonneg_right (tail4_nonneg k (q.1,q.2,0)))

theorem Normal.jet_vertical (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    VerticalJet (centered M ψ) k β d := by
  obtain ⟨K,hK,hk⟩ := N.weighted D
  refine ⟨0,le_rfl,?_⟩
  intro ε he
  have h : (fun q : Plane => K*‖q‖) 0 < ε := by simpa
  have h' : Continuous (fun q : Plane => K*‖q‖) := by fun_prop
  filter_upwards [hk,h'.continuousAt.eventually (gt_mem_nhds h)] with q hq hε u hu
  apply (hq u hu).trans
  rw [mul_assoc (K*‖q‖),mul_add (wt u),zero_mul,add_zero]
  have hp := (wt_mem hu).1
  apply mul_le_mul (show K*‖q‖ ≤ ε from le_of_lt hε) _ (by positivity) he.le
  exact add_le_add_right (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (wt_mem hu).2) _


theorem Normal.slice (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (hb : 1/8 < β) (hd : 1/8 < d) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 (0:Plane), Slice (centered M ψ) k R q.1 q.2 := by
  obtain ⟨K,hK,hk⟩ := D.vertical_bound N.vertical
  let ε := min (β-1/8) (d-1/8)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have hl : ε ≤ β-1/8 := min_le_left _ _
  have hr : ε ≤ d-1/8 := min_le_right _ _
  let R := β+d+ε
  have hR : 0 ≤ R := by unfold R; linarith
  have h : (fun q : Plane => K*‖q‖) 0 < ε := by simpa
  have h' : Continuous (fun q : Plane => K*‖q‖) := by fun_prop
  refine ⟨R,?_⟩
  filter_upwards [hk,N.plane_rates D,h'.continuousAt.eventually (gt_mem_nhds h)] with q hq hh hε
  have hm : (centered M ψ false (q.1,q.2,0)).2.2 = 0 := by
    simpa [wt] using congrArg (fun p : State => p.2.2) (hh (-1))
  have hp : (centered M ψ true (q.1,q.2,0)).2.2 = H q.1 (ψ q.1+q.2) := by
    simpa [wt] using congrArg (fun p : State => p.2.2) (hh 1)
  have h₁ := abs_le.mp (hq.trans (mul_le_mul_of_nonneg_right (le_of_lt hε) (by positivity)))
  have hx := pow_nonneg (abs_nonneg q.1) (2*k)
  have hy := sq_nonneg q.2
  unfold Slice
  rw [hm,hp]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hx,by positivity,?_,?_⟩
  · linarith only [h₁.1,mul_le_mul_of_nonneg_right hl hy,
      mul_le_mul_of_nonneg_right (show d+ε ≤ R by unfold R; linarith) hx]
  linarith only [h₁.2,mul_le_mul_of_nonneg_right hr hx,
    mul_le_mul_of_nonneg_right (show β+ε ≤ R by unfold R; linarith) hy]

end Switching.Two.Paper
