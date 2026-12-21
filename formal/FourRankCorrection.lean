module
public import MCSSStatementBase

public import FourRank

@[expose] public section

/-! Four correcting pieces. The scale is the cube root of the negative
depth, and (x,y) vary the first two scaled durations independently. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C s a₀ b₀ : ℝ} {F : State → State} {p : State}


def tail (p : State) : Word :=
  [((true,true),p.2.2+p.1),((false,true),p.2.2+p.2.1),((false,false),p.2.2),
    ((true,false),p.2.2)]

def block (σ : ℝ) (p : State) : State :=
  (X (tail p) 0,Y (tail p) 0,-1+cost (tail p) 0-σ^2*gain (tail p) 0)

def zoom (σ : ℝ) (p : State) : State :=
  (σ*p.1,σ*p.2.1,σ^3*p.2.2)

def scaledField (σ : ℝ) (i : Mode) (q : State) : State :=
  (sgn i.1,sgn i.2,12*q.1^2-80*σ^2*q.2.1^4)

theorem fields (σ : ℝ) (i : Mode) (q : State) :
    let v := scaledField σ i q
    field i (zoom σ q) = (v.1,v.2.1,σ^2*v.2.2) ∧
    scaledField 0 i q = (sgn i.1,sgn i.2,12*q.1^2) := by
  simp [field,zoom,scaledField]
  ring

theorem block_scale (σ : ℝ) (p : State) :
    run (scale σ (tail p)) (0,0,-σ^3) = zoom σ (block σ p) := by
  have hh := scaled (tail p) σ 0 0
  simp only [mul_zero] at hh
  rw [account,zoom,block,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  simp only [Prod.mk.injEq,true_and]
  ring

theorem block_xy (σ : ℝ) (p : State) :
    (block σ p).1 = 1*p.1+(-1)*p.2.1 ∧ (block σ p).2.1 = 1*p.1+1*p.2.1 := by
  simp [block,tail,X,Y,sx,sy,sgn]
  constructor <;> ring

theorem block_value (s : ℝ) : block 0 (base s) = (0,0,-1+16*s^3) := by
  ext <;> simp [block,tail,base,cost,X,Y,xCost,sx,sy,sgn]
  ring

theorem block_speed (s : ℝ) :
    HasDerivAt (fun t => (block 0 (base t)).2.2) (48*s^2) s := by
  simp only [block_value]
  apply ((((hasDerivAt_id' s).fun_pow 3).const_mul 16).const_add (-1)).congr_deriv
  norm_num
  ring

theorem block_smooth : ContDiff ℝ 1 (fun q : ℝ × State => block q.1 q.2) := by
  simp only [block,tail,X,Y,cost,gain,sx,sy,xCost,yGain]
  fun_prop

theorem block_rank (hs : 0 < s) : Regular (block 0) s := by
  have hf : ContDiff ℝ 1 (block 0) :=
    block_smooth.comp (by fun_prop : ContDiff ℝ 1 (fun p : State => ((0:ℝ),p)))
  exact regular (b := fun _ => -1) hf (by fun_prop) (block_xy 0) (by norm_num)
    (block_speed s) (by positivity)

end Rank

end Switching.Four
