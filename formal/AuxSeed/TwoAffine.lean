module

public import AuxSeed.TwoGraph
public import AuxSeed.TwoVertical

@[expose] public section

/-! Formula (1.1). Both fields are fixed throughout. In particular neither the
clock nor the graph below changes the physical controls on an arc. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

namespace Affine

def fields : Pair
  | false, (x,y,z) => (-1+87*z,x+(13*y+97*z)/2,-x-y/2+53*z/2)
  | true,  (x,y,z) => (1-87*z,x-(5*y+81*z)/2,x+y/2-49*z/2)

theorem analytic (i : Bool) (q : State) : AnalyticAt ℝ (fields i) q := by
  have x := px.analyticAt q
  have y := py.analyticAt q
  have z := pz.analyticAt q
  have hc (r : ℝ) := analyticAt_const (𝕜 := ℝ) (x := q) (v := r)
  cases i
  · exact ((hc (-1)).add ((hc 87).mul z)).prod
      ((x.add (((hc 13).mul y).add ((hc 97).mul z)).div_const).prod
      ((x.neg.sub y.div_const).add ((hc 53).mul z).div_const))
  · exact ((hc 1).sub ((hc 87).mul z)).prod
      ((x.sub (((hc 5).mul y).add ((hc 81).mul z)).div_const).prod
      ((x.add y.div_const).sub ((hc 49).mul z).div_const))

def clock (q : State) := 1 - 87*(coord.back q).2.2
def model : Pair := coord.normal fields clock

theorem clock_smooth : ContDiff ℝ 1 clock :=
  contDiff_const.sub (contDiff_const.mul coord.back_smooth.snd.snd)
theorem clock_zero : clock 0 = 1 := by simp [clock]

def presentation : Chart fields model :=
  coord.chart (fun i => (analytic i 0).contDiffAt) clock_smooth clock_zero

theorem clock_plane (x e : ℝ) : clock (x,e,0) = den x e := by
  change 1-87*(0+P x e) = 1-87*P x e
  rw [zero_add]

theorem tail_piece (x e a : ℝ) (i j : ℕ) (h : i+j=9) :
    |x^i*e^j*a| ≤ |a| * (|x|^9+|e|^9) := by
  rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_comm _ |a|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total |x| |e| with h'|h'
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← h,pow_add]
    gcongr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← h,pow_add]
    gcongr

def tail_size (x e : ℝ) := |R0 x e| + |R1 x e| + |R2 x e| + |R3 x e| + |R4 x e| + |R5 x e| + |R6 x e| + |R7 x e| + |R8 x e| + |R9 x e|
theorem tail_size_cont : Continuous (Function.uncurry tail_size) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tail_cont
  exact (((((((((h0.abs.add h1.abs).add h2.abs).add h3.abs).add h4.abs).add h5.abs).add h6.abs).add h7.abs).add h8.abs).add h9.abs)

theorem tail_estimate (x e : ℝ) :
    |wm x e-e^6| ≤ tail_size x e*(|x|^9+|e|^9) := by
  have a0 := tail_piece x e (R0 x e) 9 0 rfl
  have a1 := tail_piece x e (R1 x e) 8 1 rfl
  have a2 := tail_piece x e (R2 x e) 7 2 rfl
  have a3 := tail_piece x e (R3 x e) 6 3 rfl
  have a4 := tail_piece x e (R4 x e) 5 4 rfl
  have a5 := tail_piece x e (R5 x e) 4 5 rfl
  have a6 := tail_piece x e (R6 x e) 3 6 rfl
  have a7 := tail_piece x e (R7 x e) 2 7 rfl
  have a8 := tail_piece x e (R8 x e) 1 8 rfl
  have a9 := tail_piece x e (R9 x e) 0 9 rfl
  simp only [pow_zero,one_mul,pow_one,mul_one] at a0 a1 a8 a9
  rw [wm_exact,add_sub_cancel_left]
  unfold tail_size
  simp only [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((a0)) (a1))) (a2))) (a3))) (a4))) (a5))) (a6))) (a7))) (a8))) (a9))

theorem graph_rates (x e : ℝ) :
    (model false (x,e,0)).2.2 = wm x e / den x e ∧
    (model true (x,e,0)).2.2 = wp x e / den x e := by
  simp only [model,Shear.normal,clock_plane,Prod.smul_snd,smul_eq_mul,Shear.push,Shear.back,
    fields,zero_add]
  simp only [coord,wm,wp,em,ep,den]
  constructor <;> ring

theorem slice : ∃ K : ℝ, ∀ᶠ q in 𝓝 (0:Plane), Slice model 4 K q.1 q.2 := by
  obtain ⟨K,hk,hm⟩ := tame_tail tail_size_cont tail_estimate
  have hd : Continuous (Function.uncurry den) :=
    continuous_const.sub (continuous_const.mul coord.cp.continuous)
  have h0 : Function.uncurry den 0 = 1 := by
    change den 0 0 = 1
    rw [← clock_plane]
    exact clock_zero
  exact slice_four hk
    (hd.continuousAt.eventually_mem (Icc_mem_nhds (by rw [h0]; norm_num) (by rw [h0]; norm_num)))
    hm (sum_bounds lift_cont.1 lift_cont.2.1 lift_cont.2.2
      (by rw [jet.1]; norm_num) (by rw [jet.2]; norm_num) (z := fun x e => wp x e + wm x e) sum_exact)
    graph_rates

def B (x : ℝ) := b0 x / den x 0
def v (x : ℝ) := d0 x / b0 x

theorem v_deriv : HasDerivAt v (-51/8) 0 := by
  have hd : HasDerivAt d0 4 0 := by
    have h : DifferentiableAt ℝ d0 0 := by unfold d0; fun_prop
    convert h.hasDerivAt using 1
    unfold d0
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,deriv_div_const]
    norm_num
  have hb : HasDerivAt b0 (67/2) 0 := by
    have h : DifferentiableAt ℝ b0 0 := by unfold b0; fun_prop
    convert h.hasDerivAt using 1
    unfold b0
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,deriv_div_const]
    norm_num
  convert hd.fun_div hb (by norm_num [b0]) using 1
  · rfl
  norm_num [b0,d0]

theorem plane_horizontal (x : ℝ) :
    (model false (x,0,0)).2.1 = em x 0 / den x 0 ∧
    (model true (x,0,0)).2.1 = ep x 0 / den x 0 := by
  simp only [model,Shear.normal,clock_plane,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,Shear.push,
    Shear.back,fields,zero_add,coord,em,ep,den]
  constructor <;> ring

theorem horizontal_speed (q : State) (hq : clock q ≠ 0) :
    (model false q).1 = -1 ∧ (model true q).1 = 1 := by
  have h : -1+87*(coord.back q).2.2 = -clock q := by unfold clock; ring
  change (clock q)⁻¹ * (-1+87*(coord.back q).2.2) = -1 ∧ (clock q)⁻¹ * clock q = 1
  rw [h,mul_neg,inv_mul_cancel₀ hq]
  simp

theorem on_curve (x : ℝ) (hx : b0 x ≠ 0) (hy : den x 0 ≠ 0) :
    (model false (x,0,0)).2.1 = x*B x*(v x+1) ∧
    (model true (x,0,0)).2.1 = x*B x*(v x-1) := by
  rw [(plane_horizontal x).1,(plane_horizontal x).2,em0,ep0]
  unfold B v
  constructor <;> field_simp

theorem den0 : den 0 0 = 1 := (clock_plane 0 0).symm.trans clock_zero

theorem den_smooth : ContDiff ℝ 1 (fun x => den x 0) :=
  by
    unfold den P
    fun_prop

theorem b0_smooth : ContDiff ℝ 1 b0 := by unfold b0; fun_prop

theorem B_smooth : ContDiffAt ℝ 1 B 0 :=
  b0_smooth.contDiffAt.div den_smooth.contDiffAt (ne_of_eq_of_ne den0 one_ne_zero)

theorem v_smooth : ContDiffAt ℝ 1 v 0 :=
  (show ContDiff ℝ 1 d0 by unfold d0; fun_prop).contDiffAt.div
    b0_smooth.contDiffAt (by norm_num [b0])

theorem B_zero : B 0 ∈ Ioo (1:ℝ) 3 := by
  rw [B,den0]
  norm_num [b0]

theorem axis_speed : ∀ᶠ q in 𝓝 (0:State), (model false q).1 = -1 ∧ (model true q).1 = 1 := by
  filter_upwards [clock_smooth.continuous.continuousAt.eventually_ne
      (ne_of_eq_of_ne clock_zero one_ne_zero)] with q hq
  exact horizontal_speed q hq

theorem axis_eq : ∀ᶠ x in 𝓝 (0:ℝ),
    (model false (x,0,0)).2.1 = x*B x*(v x+1) ∧
    (model true (x,0,0)).2.1 = x*B x*(v x-1) := by
  filter_upwards [b0_smooth.continuous.continuousAt.eventually_ne
      (show b0 0 ≠ 0 by norm_num [b0]),
    den_smooth.continuous.continuousAt.eventually_ne
      (ne_of_eq_of_ne den0 one_ne_zero)] with x hx hy
  exact on_curve x hx hy

theorem named : ∃ J : Shape model 4, J.B = B ∧ J.v = v :=
  shape_of_slice (F := model) (k := 4) (by decide) presentation.changed B_smooth v_smooth
    B_zero (by norm_num [v,d0,b0]) v_deriv (by norm_num) (by norm_num) axis_speed axis_eq slice


theorem verified : Nonempty (Shape model 4) := by
  obtain ⟨J,_⟩ := named
  exact ⟨J⟩

end Affine

end ProofSeedSwitching.Two
