module
public import MCSSStatementBase

public import PaperTaylor

@[expose] public section

/-! Weighted dilation (σ,σ²,σ⁵) for the closing lemma.
Analyticity is joint in σ and all three scaled state variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

abbrev Space := ℝ × State
variable {p : State} {s x y z h a b r t κ : ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analytic_fst (p : E × F) : AnalyticAt ℝ (@Prod.fst E F) p :=
  (ContinuousLinearMap.fst ℝ E F).analyticAt _

theorem analytic_snd (p : E × F) : AnalyticAt ℝ (@Prod.snd E F) p :=
  (ContinuousLinearMap.snd ℝ E F).analyticAt _
end
attribute [scoped fun_prop] analytic_fst analytic_snd

def dilation (q : Space) : State :=
  (q.1*q.2.1,q.1^2*q.2.2.1,q.1^5*q.2.2.2)

@[simp] theorem dilation_zero (p : State) : dilation (0,p) = 0 := by
  simp [dilation]

theorem analytic_dilation (p : State) : AnalyticAt ℝ dilation (0,p) := by
  unfold dilation
  fun_prop

def Order (a b : State → ℝ) (n : ℕ) : Prop :=
  ∃ R : Space → ℝ, ∀ p : State, AnalyticAt ℝ R (0,p) ∧ R (0,p) = b p ∧
    ∀ᶠ q in 𝓝 ((0:ℝ),p), a (dilation q) = q.1^n*R q

theorem horizontal (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    Order (fun p => g p.1 p.2.1) (fun p => 2*c*ν*p.1) 1 := by
  obtain ⟨B,hB,hb⟩ := divide_transverse N.horizontal
  have ha : AnalyticAt ℝ (fun x => g x 0) 0 :=
    AnalyticAt.comp (f := fun x : ℝ => (x,(0:ℝ))) (g := Function.uncurry g) N.horizontal
      (analyticAt_id.prod analyticAt_const)
  let A := dslope (fun x => g x 0) 0
  have hA : AnalyticAt ℝ A 0 := ha.choose_spec.dslope_fslope.analyticAt
  have hA₀ : A 0 = 2*c*ν := by unfold A; rw [dslope_same,D.slope.2]
  let U : Space → Plane := fun q => ((dilation q).1,(dilation q).2.1)
  refine ⟨fun q => A (dilation q).1*q.2.1+q.1*q.2.2.1*B (U q),?_⟩
  intro p
  have hd := analytic_dilation p
  have hu : AnalyticAt ℝ U (0,p) := by unfold U; fun_prop
  have hz : U (0,p) = 0 := by simp [U]
  have h₁ : AnalyticAt ℝ (fun q => A (dilation q).1) (0,p) :=
    AnalyticAt.comp (f := fun q => (dilation q).1) (g := A) (by simp; exact hA) (by fun_prop)
  have h₂ : AnalyticAt ℝ (fun q => B (U q)) (0,p) :=
    AnalyticAt.comp (f := U) (g := B) (by rw [hz]; exact hB) hu
  refine ⟨(h₁.mul (show AnalyticAt ℝ (fun q : Space => q.2.1) (0,p) by fun_prop)).add
    ((show AnalyticAt ℝ (fun q : Space => q.1*q.2.2.1) (0,p) by fun_prop).mul h₂),
    by simp [hA₀],?_⟩
  have ht := hu.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually hb] with q h
  have h₃ : (dilation q).1*A (dilation q).1 = g (dilation q).1 0 := by
    simpa [D.slope.1] using sub_smul_dslope (fun x => g x 0) 0 (dilation q).1
  change g (dilation q).1 (dilation q).2.1 = g (dilation q).1 0+(dilation q).2.1*B (U q) at h
  rw [h,← h₃]
  unfold dilation
  ring

theorem transverse_error (D : Data g H ψ k c ν ν₁ β d) :
    Order (fun p => p.2.1-ψ p.1) (fun p => p.2.1-c*p.1^2) 2 := by
  obtain ⟨a,ha,he⟩ := D.leading
  refine ⟨fun q => q.2.2.1-c*q.2.1^2-q.1*q.2.1^3*a (dilation q).1,?_⟩
  intro p
  have hd := analytic_dilation p
  have hx : AnalyticAt ℝ (fun q => (dilation q).1) (0,p) := by fun_prop
  have ha' : AnalyticAt ℝ (fun q => a (dilation q).1) (0,p) :=
    AnalyticAt.comp (f := fun q => (dilation q).1) (g := a) (by simp; exact ha) hx
  refine ⟨(show AnalyticAt ℝ (fun q : Space => q.2.2.1-c*q.2.1^2) (0,p) by fun_prop).sub
    ((show AnalyticAt ℝ (fun q : Space => q.1*q.2.1^3) (0,p) by fun_prop).mul ha'),
    by simp,?_⟩
  have ht := hx.continuousAt.tendsto
  simp only [dilation_zero,Prod.fst_zero] at ht
  filter_upwards [ht.eventually he] with q hh
  rw [hh,id_eq]
  unfold dilation
  ring

theorem analytic_shift {E : Space → ℝ} (hE : AnalyticAt ℝ E (0,p)) :
    AnalyticAt ℝ (fun q => ((dilation q).1,q.1^2*E q)) (0,p) :=
  (show AnalyticAt ℝ (fun q => (dilation q).1) (0,p) by unfold dilation; fun_prop).prod
    ((show AnalyticAt ℝ (fun q : Space => q.1^2) (0,p) by fun_prop).mul hE)

theorem analytic_on_x {A : ℝ → ℝ} (hA : AnalyticAt ℝ A 0) (p : State) :
    AnalyticAt ℝ (fun q => A (dilation q).1) (0,p) :=
  AnalyticAt.comp (f := fun q => (dilation q).1) (g := A) (by simp; exact hA)
    (by unfold dilation; fun_prop)

end Blowup

end Switching.Two.Paper
