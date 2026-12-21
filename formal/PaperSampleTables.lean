module
public import MCSSStatementBase

public import PaperSampleLaw

@[expose] public section

/-! Concrete numerical sharp laws with recovery via the sampled
active-time mesh and the analytic coordinates of the paper. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

theorem affine_recovery :
    Recovery Affine.fields modes g potential ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) := by
  exact (affine_normal.recovered affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Affine.analytic j _) affine_section)

theorem quadratic_recovery :
    Recovery Quadratic.fields Quad.modes Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8)
      1 (7/16) := by
  exact (quadratic_normal.recovered quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Quadratic.analytic j _) quadratic_section)

theorem family_recovery (k : ℕ) (hk : 4 ≤ k) :
    Recovery (Family.fields k) (Family.fields k) Poly.g (Poly.H k) Poly.ψ
      k 1 (1/2) (1/2) 1 1 := by
  exact ((family_normal k).recovered (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Family.analytic k j _)
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => by simp⟩)

theorem affine_sample_table :
    SharpLaw Affine.fields End 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpLaw Affine.fields PC (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  TableLaw.affine
    (affine_normal.sampled_sharp affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Affine.analytic j _) affine_section)

theorem quadratic_sample_table :
    SharpLaw Quadratic.fields End 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpLaw Quadratic.fields PC (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) :=
  TableLaw.quadratic
    (quadratic_normal.sampled_sharp quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Quadratic.analytic j _) quadratic_section)

theorem family_sample_table (k : ℕ) (hk : 4 ≤ k) :
    SharpLaw (Family.fields k) End ((k:ℝ)-2) (2*k+1) 2
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    SharpLaw (Family.fields k) PC (((k:ℝ)-3)/2) (2*k+1) 4
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) :=
  TableLaw.family k hk
    ((family_normal k).sampled_sharp (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Family.analytic k j _)
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => by simp⟩)

end Switching.Two.Paper
