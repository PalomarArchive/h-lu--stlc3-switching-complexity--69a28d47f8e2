module
public import MCSSStatementBase

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Hadamard's lemma for a single real analytic coordinate. The
coefficient series uses a telescoping difference of multilinear forms.
It is jointly analytic in the other coordinates as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.AnalyticDivision
open Set Filter Metric
open scoped Topology NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : FormalMultilinearSeries ℝ E ℝ} {L : E →L[ℝ] E} {e x : E} {n : ℕ} {t : ℝ}

def slot (L : E →L[ℝ] E) (i : Fin (n+1)) (j : Fin n) : E →L[ℝ] E :=
  if i.succAbove j < i then ContinuousLinearMap.id ℝ E else L

def divided (p : FormalMultilinearSeries ℝ E ℝ) (L : E →L[ℝ] E) (e : E) :
    FormalMultilinearSeries ℝ E ℝ :=
  fun n => ∑ i : Fin (n+1), (((p (n+1)).curryMid i) e).compContinuousLinearMap (slot L i)

theorem insert (i : Fin (n+1)) (h : x-L x = t • e) :
    (fun j : Fin (n+1) => if j < i then x else if i = j then x-L x else L x) =
      i.insertNth (α := fun _ => E) (t • e) (fun j => slot L i j x) := by
  funext j
  induction j using i.succAboveCases with
  | x => simp [h]
  | p k =>
    rw [Fin.insertNth_apply_succAbove,ite_eq_right (i.succAbove_ne k).symm]
    unfold slot
    split <;> rfl

theorem difference (p : FormalMultilinearSeries ℝ E ℝ) (h : x-L x = t • e) (n : ℕ) :
    p (n+1) (fun _ => x) - p (n+1) (fun _ => L x) =
      t * divided p L e n (fun _ => x) := by
  have he := (p (n+1)).toMultilinearMap.map_sub_map_piecewise (fun _ => x)
    (fun _ => L x) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies] at he
  rw [divided,sum_apply,Finset.mul_sum]
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [insert i h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ((p (n+1)).curryMid i (t • e)) _ = _
  rw [map_smul]
  rfl

theorem divided_norm (p : FormalMultilinearSeries ℝ E ℝ) (hL : ‖L‖ ≤ 1) (he : ‖e‖ ≤ 1) (n : ℕ) :
    ‖divided p L e n‖ ≤ ((n:ℝ)+1)*‖p (n+1)‖ := by
  have hs (i : Fin (n+1)) (j : Fin n) : ‖slot L i j‖ ≤ 1 := by
    unfold slot
    split
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
    exact hL
  unfold divided
  refine (norm_sum_le _ _).trans ?_
  suffices h : ∀ i : Fin (n+1),
      ‖(((p (n+1)).curryMid i) e).compContinuousLinearMap (slot L i)‖ ≤ ‖p (n+1)‖ by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  intro i
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have h₁ := ((p (n+1)).curryMid i).le_opNorm e
  rw [ContinuousMultilinearMap.norm_curryMid] at h₁
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    (h₁.trans (mul_le_of_le_one_right (norm_nonneg _) he))
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hs i j)

end Switching.AnalyticDivision
