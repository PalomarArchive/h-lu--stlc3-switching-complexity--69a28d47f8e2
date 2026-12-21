module
public import MCSSStatementBase

public import LocalSigned

@[expose] public section

/-! To add a direction, evaluate the old endpoint at a shifted
parameter, insert one transverse flow, then undo the fixed prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F G : Action (X × U) E} {P : U → E} {B Q : E → E}

def face (F : Action (X × U) E) (t : X) (u : U) := F (0,(t,u),0)
def slice (F : Action X E) (t : X) (x : E) := F (0,t,x)
def leanBy (p : (X × U) × ℝ × U) := (p.1.1,p.1.2+p.2.2)

variable [FiniteDimensional ℝ E]

def expand (F G : Action (X × U) E) (B : E → E) : Action ((X × U) × ℝ × U) E :=
  chain (chain (change F leanBy) (change (oneStep B) (fun p => p.2.1)))
    (change G Prod.fst)

theorem expand_reverse (hV : Regular V) (h : Reversible V F G) (i) :
    ∃ R, Reversible V (expand F G (V i)) R := by
  have hl : AnalyticAt ℝ (leanBy (X := X) (U := U)) 0 := by
    exact ((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).add ((analytic_snd _).comp (analytic_snd _)))
  exact ⟨_,((h.change hl (by simp [leanBy])).chain ((one_step hV i).change
    ((analytic_fst _).comp (analytic_snd _)) rfl)).chain (h.symm.change (analytic_fst _) rfl)⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ U] in
lemma face_expand (F G : Action (X × U) E) (B : E → E) (t : X) (a : U) :
    face (expand F G B) (t,a) =
      slice G (t,a) ∘ extra (face F t) B ∘ (fun p : ℝ × U => (p.1,a+p.2)) := by
  funext p
  simp only [face,expand,chain,change,oneStep,leanBy,slice,extra,Function.comp_apply,zero_add]

lemma translated (a : U) : HasFDerivAt (fun p : ℝ × U => (p.1,a+p.2))
    (ContinuousLinearMap.id ℝ (ℝ × U)) 0 := by
  convert (hasFDerivAt_id (0:ℝ × U)).const_add ((0:ℝ),a) using 1
  funext p
  ext <;> simp

omit [FiniteDimensional ℝ E] in
lemma deriv_after {f : X → Y} {g : Y → E} {f' : X →L[ℝ] Y} {g' : Y →L[ℝ] E}
    {x : X} {y : Y} (hg : HasFDerivAt g g' y) (hf : HasFDerivAt f f' x) (h : f x = y) :
    HasFDerivAt (g ∘ f) (g'.comp f') x := by
  subst y
  exact hg.comp x hf

lemma raise {a : U} (hp : AnalyticAt ℝ P a) (hi : Function.Injective (fderiv ℝ P a))
    (hb : Ready B (P a)) (hn : ¬∃ v, fderiv ℝ P a v = B (P a))
    (hq : AnalyticAt ℝ Q (P a)) (hj : Function.Injective (fderiv ℝ Q (P a))) :
    Function.Injective (fderiv ℝ (Q ∘ extra P B ∘ (fun p : ℝ × U => (p.1,a+p.2))) 0) := by
  have hd := (hb.extra_analytic hp).differentiableAt.hasFDerivAt
  have hd' := deriv_after hd (translated a) (by simp)
  have hd'' := deriv_after hq.differentiableAt.hasFDerivAt hd' (by
    simp only [Function.comp_apply,Prod.fst_zero,Prod.snd_zero,add_zero]
    exact hb.starts.self_of_nhds)
  rw [hd''.fderiv]
  exact hj.comp ((extra_injective hb hp hi hn).comp Function.injective_id)

omit [FiniteDimensional ℝ E] in
lemma inverse_deriv (F G : E → E) (x : E) (hf : AnalyticAt ℝ F (G x))
    (hg : AnalyticAt ℝ G x) (he : ∀ᶠ y in 𝓝 x, F (G y) = y) :
    Function.Injective (fderiv ℝ G x) := by
  have hd : HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id _).congr_of_eventuallyEq he
  have hj := (hf.differentiableAt.hasFDerivAt.comp x hg.differentiableAt.hasFDerivAt).unique hd
  have hh (v : E) : fderiv ℝ F (G x) (fderiv ℝ G x v) = v := DFunLike.congr_fun hj v
  exact (show Function.LeftInverse (fderiv ℝ F (G x)) (fderiv ℝ G x) from hh).injective

end Switching.Access
