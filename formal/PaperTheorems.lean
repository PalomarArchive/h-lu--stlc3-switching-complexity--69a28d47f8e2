module
public import MCSSStatementBase

public import PaperDevelopment

@[expose] public section

/-! Main numbered results directly in the physical alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

theorem affine_development :
    Development Affine.fields modes g potential ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) :=
  affine_normal.development affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    Affine.analytic (by norm_num [Affine.fields])
    (by ext <;> norm_num [act,wt,Affine.fields]) affine_section

theorem quadratic_development :
    Development Quadratic.fields Quad.modes Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8)
      1 (7/16) :=
  quadratic_normal.development quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    Quadratic.analytic (by norm_num [Quadratic.fields])
    (by ext <;> norm_num [act,wt,Quadratic.fields]) quadratic_section

theorem family_development (k : ℕ) (hk : 4 ≤ k) :
    Development (Family.fields k) (Family.fields k) Poly.g (Poly.H k) Poly.ψ
      k 1 (1/2) (1/2) 1 1 :=
  (family_normal k).development (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (Family.analytic k)
    (by norm_num [Family.fields])
    (by ext <;> norm_num [act,wt,Family.fields,zero_pow (show 2*k ≠ 0 by omega)])
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => by simp⟩

theorem theorem11 : Theorem11 Affine.fields ∧ Theorem11 Quadratic.fields :=
  ⟨affine_development.orders.specialize,quadratic_development.orders.specialize⟩

open Physical
theorem affine_law :
    Law Affine.fields 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    Law (blend Affine.fields) (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  Law.pair affine_development.orders (TableLaw.affine affine_development.table).1
    (TableLaw.affine affine_development.table).2

theorem quadratic_law :
    Law Quadratic.fields 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    Law (blend Quadratic.fields) (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) :=
  Law.pair quadratic_development.orders (TableLaw.quadratic quadratic_development.table).1
    (TableLaw.quadratic quadratic_development.table).2

theorem family_law (k : ℕ) (hk : 4 ≤ k) :
    Law (Family.fields k) ((k:ℝ)-2) (2*k+1) 2
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    Law (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 4
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) :=
  Law.pair (family_development k hk).orders
    (TableLaw.family k hk (family_development k hk).table).1
    (TableLaw.family k hk (family_development k hk).table).2


end Switching.Two.Paper
