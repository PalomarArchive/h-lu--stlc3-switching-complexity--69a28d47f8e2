module
public import MCSSStatementBase

public import AccessibleLie

@[expose] public section

/-! A finite family of Lie words forming a frame at one point
continues to span the tangent space on a neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

theorem Generated.sum {α : Type} {X : α → E → E}
    (hz : Generated V 0) (hx : ∀ i, Generated V (X i)) (s : Finset α) :
    Generated V (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hx i).add ih

theorem FullRank.near [FiniteDimensional ℝ E] (h : FullRank V x)
    (hv : ∀ i, AnalyticAt ℝ (V i) x) : ∀ᶠ y in 𝓝 x, FullRank V y := by
  let b := Module.finBasis ℝ E
  have he : ∀ i, ∃ F, Generated V F ∧ F x = b i := fun i => h (b i)
  choose X hg hx using he
  let L := fun i => (b.coord i).toContinuousLinearMap
  let A : E → E →L[ℝ] E := fun y => ∑ i, (L i).smulRight (X i y)
  have hc : ContinuousAt A x := by
    unfold ContinuousAt A
    apply tendsto_finsetSum
    intro i _
    exact (((ContinuousLinearMap.smulRightL ℝ E E) (L i)).continuous.continuousAt.comp
      ((hg i).analytic hv).continuousAt).tendsto
  have ha (v : E) : A x v = v := by
    simp only [A,sum_apply,ContinuousLinearMap.smulRight_apply,hx]
    exact b.sum_repr v
  have hi : Function.Injective (A x) := fun v u he => (ha v).symm.trans (he.trans (ha u))
  obtain ⟨G,hG,_⟩ := h 0
  have hz : Generated V 0 := by simpa using hG.scale 0
  filter_upwards [hc (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with y hy v
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp
    (show Function.Injective (A y).toLinearMap from hy) v
  refine ⟨∑ i, L i u • X i,Generated.sum hz (fun i => (hg i).scale _) _,?_⟩
  change A y u = v at hu
  simpa only [Finset.sum_apply,Pi.smul_apply,A,sum_apply,
    ContinuousLinearMap.smulRight_apply] using hu

end Switching.Access
