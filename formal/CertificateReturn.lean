module
public import MCSSStatementBase

public import CertificateCube

@[expose] public section

/-! Strict margins in the sample certificate give a positive explicit
radius in the target space. Banach's theorem also gives uniqueness of
each duration triple in the entire closed cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Switching.Certificate
open Set Filter Metric
open scoped Topology NNReal

variable {p q x y : State} {F : State → State} {r s : ℝ} {M A : Op} {U : Entries}

open Check

def cost (F : State → State) (M : Op) (p : State) (r : ℝ) (U : Entries) :=
  Finset.univ.sup' Finset.univ_nonempty (expense F M p r U)

def cover (F : State → State) (M : Op) (p : State) (r : ℝ) (U : Entries) :=
  (r-cost F M p r U)/(1+‖M‖)

theorem Check.cost_lt (h : Check F M p r U) : cost F M p r U < r :=
  (Finset.sup'_lt_iff _).mpr fun i _ => h.expense_lt i

theorem Check.positive (h : Check F M p r U) : 0 < cover F M p r U :=
  div_pos (sub_pos.mpr h.cost_lt) (by positivity)

theorem Check.shift (h : Check F M p r U) (hq : ‖q‖ ≤ cover F M p r U) :
    MapsTo (fun t => step F M t + M q) (closedBall p r) (ball p r) := by
  intro x hx
  have hm : ‖M q‖ < r-cost F M p r U := calc
    _ ≤ ‖M‖ * cover F M p r U := (M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    _ < (1+‖M‖) * cover F M p r U :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_left _ one_pos) h.positive
    _ = r-cost F M p r U := mul_div_cancel₀ _ (by positivity)
  have hx' : ‖step F M x - p‖ ≤ cost F M p r U := (by_rows _ _).mpr fun i =>
    (h.price hx i).trans (Finset.le_sup' _ (Finset.mem_univ i))
  rw [mem_ball,dist_eq_norm,add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hx' hm).trans_eq (by ring))

theorem Check.solve (h : Check F M p r U) (hq : ‖q‖ ≤ cover F M p r U) :
    ∃ x ∈ ball p r, F x = q ∧ Function.Bijective (fderiv ℝ F x) ∧
      ∀ y ∈ closedBall p r, F y = q → y = x := by
  let G := fun t => step F M t + M q
  have hm : MapsTo G (closedBall p r) (closedBall p r) :=
    (h.shift hq).mono_right ball_subset_closedBall
  obtain ⟨K,hK,hL⟩ := h.rate
  have hg : ContractingWith K (MapsTo.restrict G _ _ hm) := by
    refine ⟨hK,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro a b
    change dist (step F M a + M q) (step F M b + M q) ≤ K * dist (a : State) b
    rw [dist_add_right]
    exact lipschitzOnWith_iff_dist_le_mul.mp hL _ a.property _ b.property
  obtain ⟨x,hx,hfx,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hg (mem_closedBall_self h.pos.le) (edist_ne_top _ _)
  have he : G x = x := hfx
  refine ⟨x,he ▸ h.shift hq hx,?_,(h.regular hx).2.2,?_⟩
  · apply (h.regular hx).2.1.1
    exact sub_eq_zero.mp (sub_eq_self.mp (show x - (M (F x)-M q) = x from
      (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact he)))
  · intro y hy hfy
    have hey : G y = y := by simp [G,step,hfy]
    exact congrArg Subtype.val (hg.fixedPoint_unique' (x := ⟨y,hy⟩) (y := ⟨x,hx⟩)
      (Subtype.ext hey) (Subtype.ext he))

theorem Check.returning (h : Check F M p r U) :
    ∃ x ∈ ball p r, F x = 0 ∧ Function.Bijective (fderiv ℝ F x) ∧
      ∀ y ∈ closedBall p r, F y = 0 → y = x :=
  h.solve ((norm_zero : ‖(0 : State)‖ = 0).trans_le h.positive.le)

end Switching.Certificate
