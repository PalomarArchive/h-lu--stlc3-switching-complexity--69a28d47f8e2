module
public import MCSSStatementBase

public import TwoAffine
public import TwoQuadratic
public import TwoFamily
public import TwoObstruction

@[expose] public section

/-! The two independent lower bounds, in the original coordinates and clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

def LowerResults (F : Pair) (k : ℕ) : Prop :=
  Necessary F k .ends ∧ Necessary F k .interval ∧
  Blocked F End ∧ Blocked F PC ∧ ¬ UniformBound F End ∧ ¬ UniformBound F PC

theorem Chart.lower {k : ℕ} (H : Chart F G) (h : Nonempty (Shape G k)) :
    LowerResults F k := by
  obtain ⟨J⟩ := h
  have he := H.necessary J .ends
  have hp := H.necessary J .interval
  have hbe := he.blocked J.order
  have hbp := hp.blocked J.order
  exact ⟨he,hp,hbe,hbp,hbe.no_uniform,hbp.no_uniform⟩

theorem Affine.lower : LowerResults Affine.fields 4 :=
  Affine.presentation.lower Affine.verified

theorem Quadratic.lower : LowerResults Quadratic.fields 4 :=
  Quadratic.presentation.lower Quadratic.verified

theorem Family.lower (k : ℕ) (hk : 4 ≤ k) : LowerResults (Family.fields k) k :=
  (Family.presentation k).lower (Family.verified k hk)

#print axioms Affine.lower
#print axioms Quadratic.lower
#print axioms Family.lower

end Switching.Two
