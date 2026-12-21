module
public import MCSSStatementBase

public import RankNeighborhood
public import TwoAffine
public import TwoQuadratic

@[expose] public section

/-! Compute brackets by honest directional derivatives of the
displayed fields in the original coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

theorem coord_deriv (L : E →L[ℝ] ℝ) (hf : DifferentiableAt ℝ F x) (v : E) :
    L (fderiv ℝ F x v) = deriv (fun t : ℝ => L (F (x + t • v))) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq _ ht (by simp)
  exact (L.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm

theorem bracket_coord (L : E →L[ℝ] ℝ) (hf : AnalyticAt ℝ F x) (hg : AnalyticAt ℝ G x) :
    L (VectorField.lieBracket ℝ F G x) =
    deriv (fun t : ℝ => L (G (x+t • F x))) 0 - deriv (fun t : ℝ => L (F (x+t • G x))) 0 := by
  rw [VectorField.lieBracket,map_sub,coord_deriv L hg.differentiableAt,coord_deriv L hf.differentiableAt]

theorem bracket_three {A B : State → State} (p : State)
    (hf : AnalyticAt ℝ A p) (hg : AnalyticAt ℝ B p) :
    VectorField.lieBracket ℝ A B p =
      (deriv (fun t : ℝ => (B (p+t • A p)).1) 0 - deriv (fun t : ℝ => (A (p+t • B p)).1) 0,
       deriv (fun t : ℝ => (B (p+t • A p)).2.1) 0 - deriv (fun t : ℝ => (A (p+t • B p)).2.1) 0,
       deriv (fun t : ℝ => (B (p+t • A p)).2.2) 0 - deriv (fun t : ℝ => (A (p+t • B p)).2.2) 0) :=
  Prod.ext (bracket_coord px hf hg)
    (Prod.ext (bracket_coord py hf hg) (bracket_coord pz hf hg))

theorem rank_three {F : Two.Pair} {A B C : State → State}
    (h₁ : Generated F A) (h₂ : Generated F B) (h₃ : Generated F C)
    {r s u v w : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (ha : A 0 = (r,0,0)) (hb : B 0 = (0,s,0)) (hc : C 0 = (u,v,w)) :
    FullRank F 0 := by
  rintro ⟨x,y,z⟩
  refine ⟨_,((h₁.scale ((x-z/w*u)/r)).add (h₂.scale ((y-z/w*v)/s))).add (h₃.scale (z/w)),?_⟩
  ext <;> simp [ha,hb,hc,hr,hs,hw]

end Switching.Access
