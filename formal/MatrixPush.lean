module
public import MCSSStatementBase

public import MatrixMotion

@[expose] public section

/-! Push the two *given* affine fields through the chart by solving
the column system. The solution is valid off the surface as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {M P : Mat} {r s x η w a b c : ℝ} {i j : Fin 4}

def flowFields : Pair
  | false, _ => (-1,0,0)
  | true, (r,η,w) => (D r η w,G r η w,H r η w)

theorem comm (r : ℝ) : inverse r * minus = minus * inverse r := by
  have h₀ : HasDerivAt inverse (inverse r * -minus) r := hasDerivAt_exp_smul_const (-minus) _
  have h₁ : HasDerivAt inverse (-minus * inverse r) r := hasDerivAt_exp_smul_const' (-minus) _
  simpa using h₀.unique h₁

theorem minus_column (r η w : ℝ) :
    inverse r *ᵥ columns η w (-1) 0 0 = homogeneous 0 (fields false (chart (r,η,w))) := by
  have h : columns η w (-1) 0 0 = minus *ᵥ Q η w := by
    funext j
    fin_cases j <;> norm_num [columns,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      minus,Q,base,dy,dz] <;> ring
  rw [h,mulVec_mulVec,comm,← mulVec_mulVec,chart_column,(matrices _).1]

theorem plus_column (r : ℝ) (h : base η w ≠ 0) :
    inverse r *ᵥ columns η w (D r η w) (G r η w) (H r η w) =
      homogeneous 0 (fields true (chart (r,η,w))) := by
  have hh : columns η w (D r η w) (G r η w) (H r η w) = pulled r *ᵥ Q η w := by
    funext j
    fin_cases j
    · exact (pulled_top _ _ _).symm
    · rw [column]
      change base η w*D r η w = _
      rw [D,mul_div_cancel₀ _ h]
      rfl
    · rw [column]
      change G r η w-dy η w*D r η w = _
      rw [G,add_sub_cancel_right]
      rfl
    rw [column]
    change H r η w + fp η * G r η w - dz η w * D r η w = _
    rw [H,sub_add_cancel,add_sub_cancel_right]
    rfl
  rw [hh,pulled,mulVec_mulVec,← mul_assoc,← mul_assoc,(cancel _).2,one_mul,
    ← mulVec_mulVec,chart_column,(matrices _).2]

theorem push (j : Bool) (q : State) (h : base q.2.1 q.2.2 ≠ 0) :
    fderiv ℝ chart q (flowFields j q) = fields j (chart q) := by
  obtain ⟨x,y,z⟩ := q
  rw [chart_action]
  cases j
  · simp only [speed,flowFields,minus_column]; rfl
  simp only [speed,flowFields,plus_column (η := y) (w := z) _ h]; rfl

theorem push_change (q : State) (h : base q.2.1 q.2.2 ≠ 0) :
    fderiv ℝ change q (flowFields false q) = (-(1-87*(chart q).2.2),0,0) ∧
    fderiv ℝ change q (flowFields true q) =
      (1-87*(chart q).2.2,G q.1 q.2.1 q.2.2,H q.1 q.2.1 q.2.2) := by
  rw [derivative_change,derivative_change,← chart_action,← chart_action,push _ _ h,push _ _ h]
  constructor
  · simp only [fields,flowFields,Prod.mk.injEq]
    exact ⟨by ring,trivial⟩
  rfl

end Switching.Two.Affine.Flow
