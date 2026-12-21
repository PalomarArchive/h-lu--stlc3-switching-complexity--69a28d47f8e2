module
public import MCSSStatementBase

public import CertificateRows

@[expose] public section

/-! Interval enclosures imply a strict contraction and regularity
throughout the closed cube. M need only be a fixed linear map. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Switching.Certificate
open Set Filter Metric
open scoped Topology NNReal

variable {p q x y : State} {F : State → State} {r s : ℝ} {M A : Op} {U : Entries}

def defect (F : State → State) (M : Op) (t : State) : Op :=
  ContinuousLinearMap.id ℝ State - M.comp (fderiv ℝ F t)

def step (F : State → State) (M : Op) (t : State) := t - M (F t)

structure Check (F : State → State) (M : Op) (p : State) (r : ℝ) (U : Entries) : Prop where
  pos : 0 < r
  smooth : ∀ x ∈ closedBall p r, DifferentiableAt ℝ F x
  box : ∀ x ∈ closedBall p r, encloses (defect F M x) U
  ratio : ∀ i, |row i (M (F p))| / r + bound U i < 1

namespace Check

theorem row_range (h : Check F M p r U) (i : Fin 3) : 0 ≤ bound U i ∧ bound U i < 1 :=
  ⟨(h.box p (mem_closedBall_self h.pos.le)).nonneg i,
    (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) h.pos.le)).trans_lt (h.ratio i)⟩

theorem regular (h : Check F M p r U) (hx : x ∈ closedBall p r) :
    Function.Bijective (M.comp (fderiv ℝ F x)) ∧
    Function.Bijective M ∧ Function.Bijective (fderiv ℝ F x) := by
  let B := fderiv ℝ F x
  have hin : Function.Injective (M.comp B).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have he : defect F M x v = v := sub_eq_self.mpr hv
    have h₁ : ‖v‖ < ‖v‖ := by
      rw [by_rows_lt]
      intro i
      have h₂ := ((row i).comp (defect F M x)).le_of_opNorm_le ((h.box _ hx).operator i) v
      rw [ContinuousLinearMap.comp_apply,he,Real.norm_eq_abs] at h₂
      exact h₂.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (h.row_range i).2)
    exact lt_irrefl _ h₁
  have hs := LinearMap.injective_iff_surjective.mp hin
  have hm : Function.Surjective M.toLinearMap :=
    Function.Surjective.of_comp (g := B) hs
  have hb : Function.Injective B.toLinearMap :=
    Function.Injective.of_comp (f := M) hin
  exact ⟨⟨hin,hs⟩,⟨LinearMap.injective_iff_surjective.mpr hm,hm⟩,
    ⟨hb,LinearMap.injective_iff_surjective.mp hb⟩⟩

theorem row_step (h : Check F M p r U)
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) (i : Fin 3) :
    |row i (step F M x - step F M y)| ≤ bound U i * ‖x-y‖ := by
  have hd : ∀ t ∈ closedBall p r, HasFDerivAt ((row i) ∘ step F M)
      ((row i).comp (defect F M t)) t := fun t ht =>
    (row i).hasFDerivAt.comp t ((hasFDerivAt_id t).fun_sub
      (M.hasFDerivAt.comp t (h.smooth t ht).hasFDerivAt))
  rw [map_sub,← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).fderiv]; exact (h.box t ht).operator i)
    (convex_closedBall p r) hy hx


theorem rate (h : Check F M p r U) :
    ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K (step F M) (closedBall p r) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (bound U) Finset.univ_nonempty
  refine ⟨⟨bound U i,(h.row_range i).1⟩,NNReal.coe_lt_coe.mp (h.row_range i).2,
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm,by_rows]
  exact fun j => (h.row_step hx hy j).trans
    (mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (norm_nonneg _))

def expense (F : State → State) (M : Op) (p : State) (r : ℝ) (U : Entries) (i : Fin 3) :=
  |row i (M (F p))| + bound U i*r

theorem expense_lt (h : Check F M p r U) (i : Fin 3) : expense F M p r U i < r := by
  have h₁ := mul_lt_mul_of_pos_right (h.ratio i) h.pos
  rwa [add_mul,div_mul_cancel₀ _ h.pos.ne',one_mul] at h₁

theorem price (h : Check F M p r U) (hx : x ∈ closedBall p r) (i : Fin 3) :
    |row i (step F M x - p)| ≤ expense F M p r U i := by
  have hd := h.row_step hx (mem_closedBall_self h.pos.le) i
  have hx' : ‖x-p‖ ≤ r := by rwa [← dist_eq_norm]
  have he : step F M x - p = (step F M x - step F M p) - M (F p) := by
    unfold step
    abel
  rw [he,map_sub,expense,add_comm]
  exact (abs_sub _ _).trans (add_le_add_left
    (hd.trans (mul_le_mul_of_nonneg_left hx' (h.row_range i).1)) _)

theorem inside (h : Check F M p r U) :
    MapsTo (step F M) (closedBall p r) (ball p r) := by
  intro x hx
  rw [mem_ball,dist_eq_norm,by_rows_lt]
  exact fun i => (h.price hx i).trans_lt (h.expense_lt i)

end Check

end Switching.Certificate
