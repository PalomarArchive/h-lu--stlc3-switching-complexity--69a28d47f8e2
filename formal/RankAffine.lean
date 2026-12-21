module
public import MCSSStatementBase

public import RankComponents

@[expose] public section

/-! Full Lie rank near zero by the first and fourth brackets with the minus field. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.AffineRank
open Two Two.Affine Filter
open scoped Topology

def B1 : State → State
  | (x,y,z) => (-174*z, -17*x-4*y+431*z-2, -x+y+4*z)

theorem B1_eq : VectorField.lieBracket ℝ (fields false) (fields true) = B1 := by
  funext p
  rw [bracket_three p (analytic _ p) (analytic true p)]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B1,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_div_const]
  constructor <;> first | ring1 | constructor <;> ring1

theorem B1_generated : Generated fields B1 := by
  rw [← B1_eq]
  exact (Generated.field false).bracket (Generated.field true)

def B2 : State → State
  | (x,y,z) => (261*x-4959*z, -276*x-264*y+6927*z+30, 15*x-24*y+3*z)

theorem B2_eq : VectorField.lieBracket ℝ (fields false) B1 = B2 := by
  funext p
  rw [bracket_three p (analytic _ p) (B1_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B1,B2,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_div_const]
  constructor <;> first | ring1 | constructor <;> ring1

theorem B2_generated : Generated fields B2 := by
  rw [← B2_eq]
  exact (Generated.field false).bracket B1_generated

def B3 : State → State
  | (x,y,z) => (3654*x+9135*y/2-217935*z/2-261,
      -12771*x/2-4599*y/2+213075*z/2+81, -603*x/2+693*y/2-2709*z/2)

theorem B3_eq : VectorField.lieBracket ℝ (fields false) B2 = B3 := by
  funext p
  rw [bracket_three p (analytic _ p) (B2_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B2,B3,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_div_const]
  constructor <;> first | ring1 | constructor <;> ring1

theorem B3_generated : Generated fields B3 := by
  rw [← B3_eq]
  exact (Generated.field false).bracket B2_generated

def B4 : State → State
  | (x,y,z) => (279531*x/2+54027*y-4460751*z/2-3654,
      -112725*x/2-149283*y/2+3276693*z/2+6120, 10152*x-2835*y-65124*z+81)

theorem B4_eq : VectorField.lieBracket ℝ (fields false) B3 = B4 := by
  funext p
  rw [bracket_three p (analytic _ p) (B3_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B3,B4,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_div_const]
  constructor <;> first | ring1 | constructor <;> ring1

theorem B4_generated : Generated fields B4 := by
  rw [← B4_eq]
  exact (Generated.field false).bracket B3_generated

theorem at_zero : FullRank fields 0 := by
  apply rank_three (Generated.field false) B1_generated B4_generated
    (r := -1) (s := -2) (u := -3654) (v := 6120) (w := 81)
    <;> norm_num [fields,B1,B4]

theorem near_zero : ∀ᶠ p in 𝓝 0, FullRank fields p := at_zero.near fun i => analytic i 0

end Switching.Access.AffineRank
