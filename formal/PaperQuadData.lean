module
public import MCSSStatementBase

public import PaperQuadratic

@[expose] public section

/-! The free quartic coefficient and all five constants for (1.2). -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

namespace Quad
open Quadratic (S lift1)
def leaf (b x : ℝ) := x^2+x^3/2+b*x^4
def remainder (b x : ℝ) :=
  -b^4*x^7/4-b^3*x^6/2+x^5*(-b^3-3*b^2/8)+x^4*(-3*b^2/2-b/8)+
  x^3*(b^3/2-3*b^2/2-3*b/4-1/64)+x^2*(b^2/4-3*b/2-1/8)+
  x*(3*b^2/2-9*b/8-3/8)+(-b^2+b/2-9/16)

theorem free_coefficient (b : ℝ) : Expansion 0 id 9 (fun x => H x (leaf b x))
    (fun x => (b^2+b/2-3/8)*x^8) := by
  refine ⟨remainder b,by unfold remainder; fun_prop,?_⟩
  filter_upwards with x
  simp only [H,P,leaf,remainder,id_eq]
  ring

theorem minimum : IsLeast (Set.range fun b : ℝ => b^2+b/2-3/8) (-7/16) := by
  refine ⟨⟨-1/4,by norm_num⟩,?_⟩
  rintro _ ⟨b,rfl⟩
  nlinarith [sq_nonneg (b+1/4)]

theorem height : Expansion 0 id 9 (fun x => H x (S x)) (fun x => -(7/16)*x^8) := by
  refine (free_coefficient (-1/4)).congr ?_ ?_
  · filter_upwards with x
    rw [show leaf (-1/4) x = S x by unfold leaf S; ring]
  filter_upwards with x
  ring

theorem slope (x : ℝ) : HasDerivAt (H x) (x^5*lift1 x) (S x) := by
  have h := hasDerivAt_id' (S x)
  unfold H P
  convert ((((((h.sub_const (x^2)).pow 2).sub ((h.pow 2).const_mul x)).add
    (h.const_mul (x^3))).add ((h.pow 3).div_const 2)).sub
    ((((h.pow 2).const_add (x^3)).pow 2).div_const 4)) using 1
  norm_num [S,lift1]
  ring

theorem curve_slope : Expansion 0 id 5 (fun x => deriv (H x) (S x)) (fun _ => 0) := by
  refine ⟨lift1,by unfold lift1; fun_prop,?_⟩
  filter_upwards with x
  rw [(slope x).deriv,zero_add]
  rfl

theorem second : deriv (deriv (H 0)) 0 = 2 := by
  have hs : AnalyticAt ℝ (fun t : ℝ => 1+t/2-t^2/4) 0 := by fun_prop
  rw [second_of_square hs]
  · norm_num
  filter_upwards with t
  unfold H P
  ring

theorem first : g 0 0 = 0 ∧ deriv (fun x => g x 0) 0 = 1 := by
  refine ⟨by norm_num [g],?_⟩
  simp [g]

theorem derivative (x : ℝ) : deriv S x = 2*x+3*x^2/2-x^3 := by
  simpa [Quadratic.H] using! (Quadratic.ds (hasDerivAt_id' x)).deriv

theorem speed : Affine.Flow.Speed (fun t => g t (S t)) (deriv S) (1/2) (1/8) := by
  refine speed_of_jet (a := 1) (b := 1) (c := 2) (d := 3/2) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨fun x => x^5/64-x^4/16-x^3/16+3*x/4+1,by fun_prop,?_⟩
    filter_upwards with x
    simp only [id_eq,g,S]
    ring
  refine ⟨fun _ => -1,analyticAt_const,?_⟩
  filter_upwards with x
  rw [derivative,id_eq]
  ring
end Quad

theorem quadratic_data :
    Data Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8) 1 (7/16) := by
  refine ⟨le_rfl,by norm_num [mem_Ioo],by unfold Quadratic.S; fun_prop,
    ?_,?_,Quad.speed,Quad.height,Quad.curve_slope,?_⟩
  · refine ⟨fun x => 1/2-x/4,by fun_prop,?_⟩
    filter_upwards with x
    simp only [id_eq,Quadratic.S]
    ring
  · norm_num [Quad.first.1,Quad.first.2]
  norm_num [Quad.second]

end Switching.Two.Paper
