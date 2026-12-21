module
public import MCSSStatementBase

public import PaperSchedules

@[expose] public section

/-! Application of the explicit sampled-word theorem to all the
normal forms of the manuscript. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

theorem affine_samples :
    SamplingLaw Affine.fields modes g potential ψ 4 (3/2) (2/3) (-17/3) (3/2)
      (369589791/1120) := by
  apply (affine_normal.samples affine_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Affine.analytic j _) affine_section).schedules
  exact fun j => contDiff_iff_contDiffAt.mpr fun x => (Affine.analytic j x).contDiffAt

theorem quadratic_samples :
    SamplingLaw Quadratic.fields Quad.modes Quad.g Quad.H Quadratic.S 4 1 (1/2) (1/8)
      1 (7/16) := by
  apply (quadratic_normal.samples quadratic_data (by constructor <;> norm_num [mem_Ioo,mem_Icc])
    (fun j => Quadratic.analytic j _) quadratic_section).schedules
  exact fun j => contDiff_iff_contDiffAt.mpr fun x => (Quadratic.analytic j x).contDiffAt

theorem family_samples (k : ℕ) (hk : 4 ≤ k) :
    SamplingLaw (Family.fields k) (Family.fields k) Poly.g (Poly.H k) Poly.ψ
      k 1 (1/2) (1/2) 1 1 := by
  apply ((family_normal k).samples (family_data k hk)
    (by constructor <;> norm_num [mem_Ioo,mem_Icc]) (fun j => Family.analytic k j _)
    ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => by simp⟩).schedules
  exact fun j => contDiff_iff_contDiffAt.mpr fun x => (Family.analytic k j x).contDiffAt

end Switching.Two.Paper
