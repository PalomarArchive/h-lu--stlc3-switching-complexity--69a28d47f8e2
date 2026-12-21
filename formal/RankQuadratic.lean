module
public import MCSSStatementBase

public import RankComponents

@[expose] public section

/-! Full Lie rank near zero by the first and fourth brackets with the minus field. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.QuadraticRank
open Two Two.Quadratic Filter
open scoped Topology

def B1 : State → State
  | (x,y,z) => (0, -2*x-y-1, -3*x^3-3*x^2*y+3*x^2*z/2-2*y-z)

theorem B1_eq : VectorField.lieBracket ℝ (fields false) (fields true) = B1 := by
  funext p
  rw [bracket_three p (analytic _ p) (analytic true p)]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B1,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_fun_pow,deriv_div_const]
  constructor <;> ring1

theorem B1_generated : Generated fields B1 := by
  rw [← B1_eq]
  exact (Generated.field false).bracket (Generated.field true)

def B2 : State → State
  | (x,y,z) => (0, 2, -9*x^4/2+12*x^2+6*x*y-3*x*z)

theorem B2_eq : VectorField.lieBracket ℝ (fields false) B1 = B2 := by
  funext p
  rw [bracket_three p (analytic _ p) (B1_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B1,B2,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_fun_pow,deriv_div_const]
  ring1

theorem B2_generated : Generated fields B2 := by
  rw [← B2_eq]
  exact (Generated.field false).bracket B1_generated

def B3 : State → State
  | (x,y,z) => (0, 0, 27*x^3-24*x-6*y+3*z)

theorem B3_eq : VectorField.lieBracket ℝ (fields false) B2 = B3 := by
  funext p
  rw [bracket_three p (analytic _ p) (B2_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B2,B3,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_fun_pow,deriv_div_const]
  ring1

theorem B3_generated : Generated fields B3 := by
  rw [← B3_eq]
  exact (Generated.field false).bracket B2_generated

def B4 : State → State
  | (x,_,_) => (0, 0, 24-90*x^2)

theorem B4_eq : VectorField.lieBracket ℝ (fields false) B3 = B4 := by
  funext p
  rw [bracket_three p (analytic _ p) (B3_generated.analytic (fun i => analytic i p))]
  obtain ⟨x,y,z⟩ := p
  simp (disch := first | fun_prop | norm_num) [fields,B3,B4,deriv_fun_add,deriv_fun_sub,
    deriv_fun_mul,deriv_fun_pow]
  ring1

theorem B4_generated : Generated fields B4 := by
  rw [← B4_eq]
  exact (Generated.field false).bracket B3_generated

theorem at_zero : FullRank fields 0 := by
  apply rank_three (Generated.field false) B1_generated B4_generated
    (r := -1) (s := -1) (u := 0) (v := 0) (w := 24)
    <;> norm_num [fields,B1,B4]

theorem near_zero : ∀ᶠ p in 𝓝 0, FullRank fields p := at_zero.near fun i => analytic i 0

end Switching.Access.QuadraticRank
