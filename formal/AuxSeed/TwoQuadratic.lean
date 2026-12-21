module

public import AuxSeed.TwoShear
public import AuxSeed.TwoVertical

@[expose] public section

/-! The independent quadratic pair (1.2). In particular nothing about the
physical last coordinate is inferred from the affine example. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

namespace Quadratic

def fields : Pair
  | false, (x,_,_) => (-1,0,-3*x^2)
  | true, (x,y,z) => (1,x+(x+y/2)^2,3*x^2+2*x*y+y^2+(x+y)*z-z^2/4)

theorem analytic (i : Bool) (q : State) : AnalyticAt ℝ (fields i) q := by
  have x := px.analyticAt q
  have y := py.analyticAt q
  have z := pz.analyticAt q
  have hc (r : ℝ) := analyticAt_const (𝕜 := ℝ) (x := q) (v := r)
  cases i
  · exact (hc (-1)).prod ((hc 0).prod ((hc (-3)).mul (x.pow 2)))
  · exact (hc 1).prod ((x.add ((x.add y.div_const).pow 2)).prod
      ((((((hc 3).mul (x.pow 2)).add (((hc 2).mul x).mul y)).add (y.pow 2)).add
        ((x.add y).mul z)).sub (z.pow 2).div_const))

def S (x : ℝ) := x^2+x^3/2-x^4/4
def H (x : ℝ) := 2*x+3*x^2/2-x^3
def P (x e : ℝ) := x^3+(e+S x)^2

theorem ds {f : ℝ → ℝ} {t r : ℝ} (h : HasDerivAt f r t) :
    HasDerivAt (fun z => S (f z)) (H (f t)*r) t := by
  convert ((h.fun_pow 2).add ((h.fun_pow 3).div_const 2)).sub ((h.fun_pow 4).div_const 4) using 1
  · rfl
  unfold H
  ring

def coord : Shear where
  S := S
  H := H
  P := P
  A x e := 3*x^2+2*(e+S x)*H x
  B x e := 2*(e+S x)
  S0 := by norm_num [S]
  P0 := by norm_num [P,S]
  cs := by unfold S; fun_prop
  ch := by unfold H; fun_prop
  cp := by unfold Function.uncurry P S; fun_prop
  ca := by unfold Function.uncurry H S; fun_prop
  cb := by unfold Function.uncurry S; fun_prop
  ds := ds
  dp := by
    intro f g t r s h j
    convert (h.fun_pow 3).add ((j.add (ds h)).fun_pow 2) using 1
    · rfl
    simp only [Pi.add_apply]
    ring

def model : Pair := coord.normal fields (fun _ => 1)
def presentation : Chart fields model :=
  coord.chart (fun i => (analytic i 0).contDiffAt) contDiff_const rfl

def lift0 (x : ℝ) := -x^8/1024 + x^7/128 - x^6/128 - x^5/16 + 9*x^4/128 + 17*x^3/64 - 3*x/4 - 7/16
def lift1 (x : ℝ) := x^7/64 - 3*x^6/32 + 5*x^4/8 + 3*x^3/32 - 13*x^2/8 - 15*x/8 + 1
def lift2 (x e : ℝ) := -e^2/4 + e*x^4/4 - e*x^3/2 - e*x^2 + e/2 -
  3*x^8/32 + 3*x^7/8 + 3*x^6/8 - 3*x^5/2 - 15*x^4/8 + x^3/4 + 3*x^2/2 - x + 1

def wp (x e : ℝ) := x^8*lift0 x + x^5*e*lift1 x + e^2*lift2 x e

theorem graph_rates (x e : ℝ) :
    (model false (x,e,0)).2.2 = 0 / (1:ℝ) ∧
    (model true (x,e,0)).2.2 = wp x e / (1:ℝ) := by
  simp [model,Shear.normal,Shear.back,Shear.push,coord,fields,P,H,S,wp,lift0,lift1,lift2]
  ring

theorem slice : ∃ K : ℝ, ∀ᶠ q in 𝓝 (0:Plane), Slice model 4 K q.1 q.2 := by
  refine slice_four (m := fun _ _ => 0) (p := wp) (den := fun _ _ => 1)
    (K := 2) le_rfl (Eventually.of_forall (fun _ => by norm_num)) ?_ ?_ graph_rates
  · filter_upwards with q
    unfold LowTail
    refine ⟨?_,by positivity,by positivity⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  · apply sum_bounds (A := lift0) (B := lift1) (E := lift2) (z := fun x e => wp x e + 0)
    · unfold lift0; fun_prop
    · unfold lift1; fun_prop
    · unfold Function.uncurry lift2; fun_prop
    · norm_num [lift0]
    · norm_num [lift2]
    · intro x e; exact add_zero _

def D (x : ℝ) := (1+x*(1+(x+x^2/2-x^3/4)/2)^2)/2
def B (x : ℝ) := 2+3*x/2-x^2-D x
def v (x : ℝ) := D x / B x

theorem v_deriv : HasDerivAt v (1/9) 0 := by
  have h : DifferentiableAt ℝ v 0 := by
    unfold v B D; fun_prop (disch := norm_num)
  convert h.hasDerivAt using 1
  unfold v B D
  simp (disch := first | fun_prop | norm_num) [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,
    deriv_fun_pow,deriv_div_const,deriv_fun_div]
  norm_num

theorem named : ∃ J : Shape model 4, J.B = B ∧ J.v = v := by
  have hb : ContDiff ℝ 1 B := by unfold B D; fun_prop
  have hn : B 0 ≠ 0 := by norm_num [B,D]
  have hv : ContDiffAt ℝ 1 v 0 :=
    (show ContDiff ℝ 1 D by unfold D; fun_prop).contDiffAt.div hb.contDiffAt hn
  refine shape_of_slice (by decide) presentation.changed (B := B) (v := v)
    hb.contDiffAt hv (by norm_num [B,D]) (by norm_num [v,D,B]) v_deriv (by norm_num)
    (by norm_num) ?_ ?_ slice
  · filter_upwards with q
    simp [model,Shear.normal,Shear.push,fields]
  · filter_upwards [hb.continuous.continuousAt.eventually_ne hn] with x hx
    simp [model,Shear.normal,Shear.push,Shear.back,fields,coord,v]
    constructor <;> field_simp
    · unfold H B; ring
    · unfold S H B D; ring

theorem verified : Nonempty (Shape model 4) := by
  obtain ⟨J,_⟩ := named
  exact ⟨J⟩

end Quadratic

end ProofSeedSwitching.Two
