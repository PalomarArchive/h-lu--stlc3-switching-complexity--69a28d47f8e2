module
public import MCSSStatementBase

public import PaperLimitVariation
public import PhysicalSegment

@[expose] public section

/-! A differentiable solution operator near each reference leg. At
zero scale it agrees locally with the polynomial limiting flow. -/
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
variable {R : ℝ → Pair} {j : Bool}


def pole (j : Bool) : ℝ := if j then 1 else -1
def move (κ c β : ℝ) (j : Bool) (p : State) (h : ℝ) : State :=
  if j then rise κ c β p h else down p h

theorem pole_allowed (j : Bool) : End (pole j) := by cases j <;> simp [pole,End]

theorem pole_act (F : Pair) (j : Bool) : act F (pole j) = F j := by
  funext p
  cases j <;> simp [pole]

@[simp] theorem move_zero (κ c β : ℝ) (j : Bool) (p : State) :
    move κ c β j p 0 = p := by cases j <;> simp [move]

theorem move_deriv (κ c β : ℝ) (j : Bool) (p : State) (t : ℝ) :
    HasDerivAt (move κ c β j p) (model κ c β j (move κ c β j p t)) t := by
  cases j
  · simpa only [act_left] using! down_deriv κ c β p t
  simpa only [act_right] using! rise_deriv κ c β p t

theorem segment_value {w : State} (h₁ : Physical.Segment (model κ c β j) h p w) :
    w = move κ c β j p h := by
  have hc : ContDiff ℝ 1 (model κ c β j) := by
    cases j
    · exact contDiff_const
    change ContDiff ℝ 1 (fun p : State => ((1,κ*p.1,β*(p.2.1-c*p.1^2)^2) : State))
    fun_prop
  exact Physical.Segment.unique hc h₁ ⟨h₁.1,move κ c β j p,move_zero _ _ _ _ _,rfl,
    fun t _ => (move_deriv κ c β j p t).hasDerivWithinAt⟩

def LegMap (R : ℝ → Pair) (κ c β : ℝ) (j : Bool)
    (q : Param State) (b : State) : Prop :=
  (∃ l : Leg (R q.1) (pole j) q.2.1 b, l.h = q.2.2) ∧
  (q.1 = 0 → b = move κ c β j q.2.1 q.2.2)

theorem local_leg (H : Scaled M κ c β R) (j : Bool) (p : State) (hh : 0 < h) :
    ∃ (Φ : Param State → State) (B : Param State →L[ℝ] State),
      HasStrictFDerivAt Φ B (0,p,h) ∧ ∀ᶠ q in 𝓝 (0,p,h), LegMap R κ c β j q (Φ q) := by
  let f := fun q : Space => R q.1 j q.2
  have hf (x : State) : f (0,x) = model κ c β j x := by simp [f,H.1]
  have hc (x : State) : AnalyticAt ℝ f (0,x) := (H.2 x).1 j
  have hg (t : ℝ) : HasDerivAt (move κ c β j p) (f (0,move κ c β j p t)) t := by
    rw [hf]
    exact move_deriv κ c β j p t
  obtain ⟨Φ,B,hB,hΦ⟩ := local_endpoint hh hc (move_zero κ c β j p) hg
    (fun y => cube_zero (A := pointwise (x := input ((0,p,h),y)) (f := f)
      (fun _ => hc _)) (fun t => triangular (hc _) hf) h)
  refine ⟨Φ,B,hB,?_⟩
  filter_upwards [hΦ] with q hq
  obtain ⟨ht,G,h₀,h₁,hd⟩ := hq
  refine ⟨⟨⟨q.2.2,ht,G,h₀,h₁,fun t ht => (hd t ht).continuousAt.continuousWithinAt,
    fun t ht => ?_⟩,rfl⟩,?_⟩
  · rw [pole_act]
    exact hd t (Ioo_subset_Icc_self ht)
  intro he
  apply segment_value
  refine ⟨ht,G,h₀,h₁,?_⟩
  intro t ht
  rw [← hf,← he]
  exact (hd t ht).hasDerivWithinAt

end Blowup

end Switching.Two.Paper
