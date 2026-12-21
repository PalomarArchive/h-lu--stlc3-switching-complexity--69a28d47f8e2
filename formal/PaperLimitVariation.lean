module
public import MCSSStatementBase

public import VariationSolution
public import PaperLimitJacobian

@[expose] public section

/-! The spatial variation of each limiting field is strictly lower
triangular. The integral operator inherits this property along every
continuous path, regardless of the length of the leg. -/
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

open Variation

def Triangular (A : Space →L[ℝ] State) : Prop :=
  ∀ v : State, (A (0,v)).1 = 0 ∧ (v.1 = 0 → (A (0,v)).2.1 = 0) ∧
    (v.1 = 0 → v.2.1 = 0 → A (0,v) = 0)

theorem triangular {f : Space → State} {j : Bool}
    (h : AnalyticAt ℝ f (0,p)) (hf : ∀ x : State, f (0,x) = model κ c β j x) :
    Triangular (fderiv ℝ f (0,p)) := by
  intro v
  let q := fun t : ℝ => ((0:ℝ),p+t • v)
  have hl : HasDerivAt q (0,v) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have hd := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp [q])
  refine ⟨?_,?_,?_⟩
  · apply (px.hasFDerivAt.comp_hasDerivAt _ hd).unique
    apply (hasDerivAt_const (0:ℝ) (model κ c β j p).1).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by cases j <;> simp [q,px,hf,model]
  · intro hv
    apply (py.hasFDerivAt.comp_hasDerivAt _ hd).unique
    apply (hasDerivAt_const (0:ℝ) (model κ c β j p).2.1).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by cases j <;> simp [q,py,hf,model,hv]
  intro hx hy
  apply hd.unique
  apply (hasDerivAt_const (0:ℝ) (model κ c β j p)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by cases j <;> simp [q,hf,model,hx,hy]

theorem cube_zero {A : Curve (Space →L[ℝ] State)} (hA : ∀ i, Triangular (A i))
    (h : ℝ) (v : Curve State) :
    step A h (step A h (step A h v)) = 0 := by
  let P := fun w : Curve State => multiply A (tag (0,w))
  have hx (i : UnitTime) : (step A h v i).1 = 0 := by
    change h * (accumulate (P v) i).1 = 0
    exact mul_eq_zero_of_right _ (accumulate_zero px (y := P v) (fun t => (hA t _).1) i)
  have hy (i : UnitTime) : (step A h (step A h v) i).2.1 = 0 := by
    change h * (accumulate (P (step A h v)) i).2.1 = 0
    exact mul_eq_zero_of_right _ (accumulate_zero py (y := P (step A h v))
      (fun t => (hA t _).2.1 (hx t)) i)
  have hh : P (step A h (step A h v)) = 0 := by
    apply ContinuousMap.ext
    intro i
    apply (hA i _).2.2 _ (hy i)
    change h * (accumulate (P (step A h v)) i).1 = 0
    exact mul_eq_zero_of_right _ (accumulate_zero px (y := P (step A h v)) (fun t => (hA t _).1) i)
  change h • accumulate (P (step A h (step A h v))) = 0
  rw [hh,map_zero,smul_zero]

end Blowup

end Switching.Two.Paper
