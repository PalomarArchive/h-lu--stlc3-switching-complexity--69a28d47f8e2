module
public import MCSSStatementBase

public import SignedReference
public import DyadicTable

@[expose] public section

/-! The link between the signed reference and the certified affine rows.
Only these two statements need the table definitions. -/
set_option autoImplicit false
noncomputable section
namespace Switching.Two.Smoothing
open Certificate.Dyadic

theorem affine_table_ref (i : Kind) (N : ℕ) (t : ℝ) :
    prediction i N t = optimalRef i (index i N t) := rfl

theorem verified_ref {i : Kind} {l : Data} {N : ℕ} {r : Display} (h : Certificate.Dyadic.Accurate i l N r) :
    Near (Certificate.Dyadic.orient r.positiveDepth (optimalRef i (index i N (Certificate.Sample.time (decode l)))))
      r.predict 1000000 := h.model

end Switching.Two.Smoothing
