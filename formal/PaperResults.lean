module
public import MCSSStatementBase

public import PaperConstants

@[expose] public section

/-! A second derivation of the sharp table. All normal coordinates
here are the actual analytic coordinates given in the paper. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

theorem affine : Conclusions Affine.fields (centered modes ψ) back
    4 (3/2) (2/3) (-17/3) (3/2) (369589791/1120) := by
  apply affine_normal.conclusions affine_data _ (fun j => Affine.analytic j _)
  constructor <;> norm_num [mem_Ioo,mem_Icc]

theorem quadratic : Conclusions Quadratic.fields (centered Quad.modes Quadratic.S)
    Quad.shift.back 4 1 (1/2) (1/8) 1 (7/16) := by
  apply quadratic_normal.conclusions quadratic_data _ (fun j => Quadratic.analytic j _)
  constructor <;> norm_num [mem_Ioo,mem_Icc]

theorem family (k : ℕ) (hk : 4 ≤ k) :
    Conclusions (Family.fields k) (centered (Family.fields k) Poly.ψ)
      id k 1 (1/2) (1/2) 1 1 := by
  apply (family_normal k).conclusions (family_data k hk) _ (fun j => Family.analytic k j _)
  constructor <;> norm_num [mem_Ioo,mem_Icc]

theorem affine_table :
    SharpLaw Affine.fields End 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpLaw Affine.fields PC (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  TableLaw.affine affine.sharp

theorem quadratic_table :
    SharpLaw Quadratic.fields End 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpLaw Quadratic.fields PC (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) :=
  TableLaw.quadratic quadratic.sharp

theorem family_table (k : ℕ) (hk : 4 ≤ k) :
    SharpLaw (Family.fields k) End ((k:ℝ)-2) (2*k+1) 2
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    SharpLaw (Family.fields k) PC (((k:ℝ)-3)/2) (2*k+1) 4
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) :=
  TableLaw.family k hk (family k hk).sharp

end Switching.Two.Paper
