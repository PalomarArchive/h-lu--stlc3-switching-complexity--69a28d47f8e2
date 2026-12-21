module
public import MCSSStatementBase

public import PaperCoordinates
public import TwoFamily

@[expose] public section

/-! For all fixed k ≥ 4 the polynomial model is already in the
coordinates of the paper. Its active-time speed is (1+x)/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

namespace Poly
def g (x _ : ℝ) := x+x^2
def H (k : ℕ) (x y : ℝ) := (y-x^2)^2-x^(2*k)


theorem clock (F : Pair) : Accurate F F id := by
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro C _ b w _
  exact ⟨w,rfl,by simp [sq_nonneg]⟩

theorem tangent : Affine.Flow.Tangent (id : State → State) :=
  ⟨rfl,analyticAt_id,(ContinuousLinearMap.id ℝ State).hasFDerivAt⟩

theorem rates (k : ℕ) (p : State) (u : ℝ) :
    act (Family.fields k) u p = (u,wt u*g p.1 p.2.1,wt u*H k p.1 p.2.1) := by
  ext <;> simp [act,Family.fields,wt,g,H]
  ring

theorem derivative (x : ℝ) : deriv ψ x = 2*x := by
  unfold ψ
  simp

theorem speed : Affine.Flow.Speed (fun x => g x (ψ x)) (deriv ψ) (1/2) (1/2) := by
  refine speed_of_jet (a := 1) (b := 1) (c := 2) (d := 0) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  · exact Expansion.agree (by simp [g]) _ _
  exact Expansion.agree (by simp [Filter.EventuallyEq,derivative]) _ _

theorem formula (x : ℝ) :
    cancelRatio (fun t => g t (ψ t)) (deriv ψ) x = (1+x)/2 := by
  rcases eq_or_ne x 0 with rfl|hx
  · simpa using speed.at_zero
  rw [cancelRatio,dslope_of_ne _ hx,dslope_of_ne _ hx]
  simp only [slope,vsub_eq_sub,smul_eq_mul,derivative,sub_zero,g,zero_pow (by decide : 2 ≠ 0),
    zero_add,mul_zero]
  field_simp

theorem transverse (k : ℕ) (x y : ℝ) : deriv (H k x) y = 2*(y-x^2) := by
  unfold H
  simp
end Poly

theorem family_normal (k : ℕ) :
    Normal (Family.fields k) (Family.fields k) id id (fun _ => 1) Poly.g (Poly.H k) := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt 0
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt 0
  refine ⟨Poly.tangent,Poly.tangent,.of_forall fun _ => rfl,.of_forall fun _ => rfl,
    .of_forall fun _ => ⟨rfl,rfl⟩,.of_forall fun _ => ⟨rfl,rfl⟩,
    analyticAt_const,rfl,.of_forall fun _ => one_pos,?_,?_,
    ⟨Poly.clock _,Poly.clock _⟩,fun j => Family.analytic k j _,hx.add (hx.pow 2),
    ((hy.sub (hx.pow 2)).pow 2).sub (hx.pow (2*k)),
    fun _ => 0,fun _ => 0,analyticAt_const,analyticAt_const,?_⟩
  · simp
  · simp
  filter_upwards with p
  intro u
  simp only [Poly.rates,zero_mul,add_zero]

theorem family_data (k : ℕ) (hk : 4 ≤ k) :
    Data Poly.g (Poly.H k) Poly.ψ k 1 (1/2) (1/2) 1 1 := by
  refine ⟨hk,by norm_num [mem_Ioo],by unfold Poly.ψ; fun_prop,
    Expansion.agree (by simp [Filter.EventuallyEq,Poly.ψ]) _ _,?_,Poly.speed,?_,?_,?_⟩
  · simp [Poly.g]
  · exact Expansion.agree (by simp [Poly.H,Poly.ψ]) _ _
  · exact Expansion.agree (by simp [Poly.transverse,Poly.ψ]) _ _
  rw [show deriv (Poly.H k 0) = fun y => 2*(y-0^2) from funext (Poly.transverse k 0)]
  simp

end Switching.Two.Paper
