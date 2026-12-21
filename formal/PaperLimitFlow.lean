module
public import MCSSStatementBase

public import PaperVerticalScale

@[expose] public section

/-! Explicit polynomial flows of the limiting fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}

def primitive (D R x : ℝ) := R^2*x+2*D*R*x^3/3+D^2*x^5/5

theorem primitive_deriv (D R x : ℝ) :
    HasDerivAt (primitive D R) ((R+D*x^2)^2) x := by
  have hd := hasDerivAt_id' x
  convert (((hd.const_mul (R^2)).fun_add (((hd.fun_pow 3).const_mul (2*D*R)).div_const 3)).fun_add
    (((hd.fun_pow 5).const_mul (D^2)).div_const 5)) using 1
  · rfl
  norm_num
  ring

def down (p : State) (t : ℝ) : State := (p.1-t,p.2)
def rise (κ c β : ℝ) (p : State) (t : ℝ) : State :=
  let R := p.2.1-κ/2*p.1^2
  let D := κ/2-c
  (p.1+t,R+κ/2*(p.1+t)^2,
    p.2.2+β*(primitive D R (p.1+t)-primitive D R p.1))

@[simp] theorem down_zero (p : State) : down p 0 = p := by simp [down]
@[simp] theorem rise_zero (κ c β : ℝ) (p : State) : rise κ c β p 0 = p := by
  simp [rise]

theorem down_deriv (κ c β : ℝ) (p : State) (t : ℝ) :
    HasDerivAt (down p) (act (model κ c β) (-1) (down p t)) t := by
  rw [act_left,model]
  exact ((hasDerivAt_id' t).const_sub p.1).prodMk (hasDerivAt_const t p.2)

theorem rise_deriv (κ c β : ℝ) (p : State) (t : ℝ) :
    HasDerivAt (rise κ c β p) (act (model κ c β) 1 (rise κ c β p t)) t := by
  let R := p.2.1-κ/2*p.1^2
  let D := κ/2-c
  have hx := (hasDerivAt_id' t).const_add p.1
  have hy := (((hx.fun_pow 2).const_mul (κ/2)).const_add R)
  have hz := ((((primitive_deriv D R _).comp t hx).sub_const (primitive D R p.1)).const_mul β).const_add
    p.2.2
  rw [act_right,model]
  convert hx.prodMk (hy.prodMk hz) using 1
  · rfl
  ext <;> simp [rise,R,D] <;> (first | ring1 | ring_nf)
  simp

def minus (κ c β : ℝ) (p : State) (ht : 0 < t) :
    Leg (model κ c β) (-1) p (down p t) where
  h := t
  pos := ht
  g := down p
  start := down_zero p
  finish := rfl
  cont := fun s _ => (down_deriv κ c β p s).continuousAt.continuousWithinAt
  ode := fun s _ => down_deriv κ c β p s

def plus (κ c β : ℝ) (p : State) (ht : 0 < t) :
    Leg (model κ c β) 1 p (rise κ c β p t) where
  h := t
  pos := ht
  g := rise κ c β p
  start := rise_zero _ _ _ _
  finish := rfl
  cont := fun s _ => (rise_deriv κ c β p s).continuousAt.continuousWithinAt
  ode := fun s _ => rise_deriv κ c β p s

end Blowup

end Switching.Two.Paper
