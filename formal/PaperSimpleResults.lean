module
public import MCSSStatementBase

public import PaperSimpleOrder

@[expose] public section

/-! Theorem 1.1 directly via the constructions of Sections 2–3. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

theorem affine_simple :
    SimpleLaw Affine.fields modes g potential ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) ∧ Orders Affine.fields 4 :=
  affine_normal.simple_orders affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    Affine.analytic (by norm_num [Affine.fields])
    (by ext <;> norm_num [act,wt,Affine.fields]) affine_section

theorem quadratic_simple :
    SimpleLaw Quadratic.fields Quad.modes Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8)
      1 (7/16) ∧ Orders Quadratic.fields 4 :=
  quadratic_normal.simple_orders quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    Quadratic.analytic (by norm_num [Quadratic.fields])
    (by ext <;> norm_num [act,wt,Quadratic.fields]) quadratic_section

theorem family_simple (k : ℕ) (hk : 4 ≤ k) :
    SimpleLaw (Family.fields k) (Family.fields k) Poly.g (Poly.H k) Poly.ψ
      k 1 (1/2) (1/2) 1 1 ∧ Orders (Family.fields k) k :=
  (family_normal k).simple_orders (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (Family.analytic k)
    (by norm_num [Family.fields])
    (by ext <;> norm_num [act,wt,Family.fields,zero_pow (show 2*k ≠ 0 by omega)])
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => by simp⟩

theorem simple_theorem11 : Theorem11 Affine.fields ∧ Theorem11 Quadratic.fields :=
  ⟨affine_simple.2.specialize,quadratic_simple.2.specialize⟩

end Switching.Two.Paper
