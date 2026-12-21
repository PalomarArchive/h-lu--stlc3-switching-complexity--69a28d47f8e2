module

public import AuxSeed.TwoShear
public import AuxSeed.TwoShape

@[expose] public section

/-! The degree parameter in (6.1) is fixed independently of both budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

namespace Family
variable (k : ℕ)

def fields : Pair
  | false, _ => (-1,0,0)
  | true, (x,y,_) => (1,x+x^2,(y-x^2)^2-x^(2*k))

theorem analytic (i : Bool) (q : State) : AnalyticAt ℝ (fields k i) q := by
  have x := px.analyticAt q
  have y := py.analyticAt q
  cases i
  · exact analyticAt_const
  · exact (analyticAt_const (v := (1:ℝ))).prod
      ((x.add (x.pow 2)).prod (((y.sub (x.pow 2)).pow 2).sub (x.pow (2*k))))

def coord : Shear where
  S x := x^2
  H x := 2*x
  P _ _ := 0
  A _ _ := 0
  B _ _ := 0
  S0 := by norm_num
  P0 := rfl
  cs := by fun_prop
  ch := by fun_prop
  cp := contDiff_const
  ca := contDiff_const
  cb := contDiff_const
  ds := fun h => by simpa using h.fun_pow 2
  dp := by intro f g t r s _ _; simp; exact hasDerivAt_const _ _

def model : Pair := coord.normal (fields k) (fun _ => 1)
def presentation : Chart (fields k) (model k) :=
  coord.chart (fun i => (analytic k i 0).contDiffAt) contDiff_const rfl

theorem minus (q : State) : model k false q = (-1,2*q.1,0) := by
  simp [model,Shear.normal,fields,Shear.push,coord]

theorem plus (x e w : ℝ) : model k true (x,e,w) = (1,x^2-x,e^2-x^(2*k)) := by
  simp [model,Shear.normal,fields,Shear.push,Shear.back,coord]
  ring

theorem slice (x e : ℝ) : Slice (model k) k 1 x e := by
  unfold Slice
  rw [minus,plus]
  simp only [show |x|^(2*k) = x^(2*k) from (even_two_mul k).pow_abs x]
  have hx : 0 ≤ x^(2*k) := (even_two_mul k).pow_nonneg x
  refine ⟨by linarith,by positivity,by linarith [sq_nonneg e],by linarith⟩

def B (x : ℝ) := (3-x)/2
def v (x : ℝ) := (1+x)/(3-x)

theorem v_deriv : HasDerivAt v (4/9) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  convert (h.const_add 1).fun_div (h.const_sub 3) (by norm_num) using 1
  · rfl
  norm_num

theorem named (hk : 4 ≤ k) : ∃ J : Shape (model k) k, J.B = B ∧ J.v = v := by
  refine shape_of_slice hk (presentation k).changed (B := B) (v := v)
    (by unfold B; fun_prop) (by unfold v; fun_prop (disch := norm_num))
    (by norm_num [B]) (by norm_num [v]) v_deriv (by norm_num) (by norm_num)
    ?_ ?_ ⟨1,Eventually.of_forall (fun q => slice k q.1 q.2)⟩
  · filter_upwards with q
    rw [minus,plus]
    exact ⟨rfl,rfl⟩
  · filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 3)] with x hx
    change x < 3 at hx
    have hn := (sub_pos.mpr hx).ne'
    rw [minus,plus]
    simp only [B,v]
    constructor <;> field_simp <;> ring

theorem verified (hk : 4 ≤ k) : Nonempty (Shape (model k) k) := by
  obtain ⟨J,_⟩ := named k hk
  exact ⟨J⟩

end Family

end ProofSeedSwitching.Two
