module
public import MCSSStatementBase

/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted here from STLC3 (AnalyticInverse, Implicit).
Only general analytic lemmas are retained. Imports and namespace changed.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace Switching.Low

section Analytic

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma analytic_eval {f : H → E →L[ℝ] G} {g : H → E} {x : H}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] G)).analyticAt_bilinear _).comp (hf.prod hg)

lemma analytic_fst (x : E × G) : AnalyticAt ℝ Prod.fst x :=
  (ContinuousLinearMap.fst ℝ E G).analyticAt x

lemma analytic_snd (x : E × G) : AnalyticAt ℝ Prod.snd x :=
  (ContinuousLinearMap.snd ℝ E G).analyticAt x

/-- The analytic inverse theorem with a specified derivative, in Banach spaces. -/
theorem analytic_inverse [CompleteSpace E] {f : E → G} {x : E} {D : E ≃L[ℝ] G}
    (hf : AnalyticAt ℝ f x) (hd : HasFDerivAt f D.toContinuousLinearMap x) :
    ∃ g : G → E, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  have hs := hf.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  let R := hs.toOpenPartialHomeomorph f
  have hR : x ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have hS : f x ∈ R.target := R.map_source hR
  refine ⟨R.symm, ?_, R.left_inv hR, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hf
    have he : p 1 = (continuousMultilinearCurryFin1 ℝ E G).symm D.toContinuousLinearMap := by
      exact (continuousMultilinearCurryFin1 ℝ E G).eq_symm_apply.mpr (hp.hasFDerivAt.unique hd)
    exact (R.hasFPowerSeriesAt_symm hR hp he).analyticAt
  · filter_upwards [R.open_target.mem_nhds hS] with y hy
    exact R.right_inv hy
  · filter_upwards [R.open_source.mem_nhds hR] with z hz
    exact R.left_inv hz

namespace OperatorEquation

abbrev Data (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] := (G →L[ℝ] E) × E

/-- The linear term from V(0) is put into the forcing. This gives the identity
derivative independently of the field values at the starting point. -/
def change (V : E → G) (p : Data E G) : Data E G :=
  (p.1, p.2 - p.1 (V p.2 - V 0))

variable {V : E → G}
lemma analytic_change (hv : AnalyticAt ℝ V 0) :
    AnalyticAt ℝ (change V) 0 ∧
    HasFDerivAt (change V) (ContinuousLinearEquiv.refl ℝ (Data E G)).toContinuousLinearMap 0 := by
  have hf := analytic_fst (0 : Data E G)
  have hg := analytic_snd (0 : Data E G)
  have h₁ : AnalyticAt ℝ (fun p : Data E G => V p.2 - V 0) 0 :=
    (hv.comp (f := Prod.snd) hg).sub analyticAt_const
  refine ⟨hf.prod (hg.sub (analytic_eval hf h₁)), ?_⟩
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Data E G))).clm_apply
    h₁.differentiableAt.hasFDerivAt
  have hi := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Data E G))).prodMk
    (hasFDerivAt_snd.sub hd)
  convert! hi using 1
  ext p <;> simp


/-- Analytic solution operator for z = a + A(V z) near zero. The second
identity recovers any sufficiently small solution, with no regularity requirement
on the dependence of A on an external parameter. -/
theorem solve [CompleteSpace E] (hv : AnalyticAt ℝ V 0) :
    ∃ S : Data E G → E, AnalyticAt ℝ S 0 ∧ S 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : Data E G), S p = p.2 + p.1 (V (S p))) ∧
      (∀ᶠ p in 𝓝 (0 : Data E G), S (p.1, p.2 - p.1 (V p.2)) = p.2) := by
  have hz : change V (0 : Data E G) = 0 := by simp [change]
  obtain ⟨h₁, h₂⟩ := analytic_change hv
  obtain ⟨g, hg, hg₀, hr, hl⟩ := analytic_inverse h₁ h₂
  rw [hz] at hg hg₀ hr
  let R := fun p : Data E G => (p.1, p.2 + p.1 (V 0))
  have hR : AnalyticAt ℝ R 0 :=
    (analytic_fst _).prod ((analytic_snd _).add (analytic_eval (analytic_fst _) analyticAt_const))
  have hR₀ : R 0 = 0 := by simp [R]
  have hgR := (show AnalyticAt ℝ g (R 0) from hR₀.symm ▸ hg).comp hR
  refine ⟨fun p => (g (R p)).2, (analytic_snd _).comp hgR, ?_, ?_, ?_⟩
  · simp [hR₀, hg₀]
  · have ht := hR.continuousAt.tendsto
    rw [hR₀] at ht
    filter_upwards [ht.eventually hr] with p hp
    have hfst := congrArg Prod.fst hp
    change (g (R p)).1 = p.1 at hfst
    have hsnd : (g (R p)).2 - (g (R p)).1 (V (g (R p)).2 - V 0) = p.2 + p.1 (V 0) :=
      congrArg Prod.snd hp
    rw [hfst, map_sub, sub_sub_eq_add_sub, add_sub_right_comm] at hsnd
    exact sub_eq_iff_eq_add.mp (add_right_cancel hsnd)
  · filter_upwards [hl] with p hp
    have he : R (p.1, p.2 - p.1 (V p.2)) = change V p := by
      simp only [R, change, map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [he, hp]

end OperatorEquation
end Analytic

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def triangular (L : E × H →L[ℝ] H) (h : ∀ y, L (0,y) = y) :
    (E × H) ≃L[ℝ] (E × H) := by
  have he (x : E) (y : H) : L (x,y) = L (x,0) + y := by
    simpa [h] using L.map_add (x,0) (0,y)
  exact
    { toFun := fun p => (p.1,L p)
      invFun := fun p => (p.1,p.2 - L (p.1,0))
      map_add' := fun x y => Prod.ext rfl (map_add _ _ _)
      map_smul' := fun c x => Prod.ext rfl (map_smul _ _ _)
      left_inv := by rintro ⟨x,y⟩; simp [he x y]
      right_inv := by rintro ⟨x,y⟩; dsimp; rw [he, add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- Analytic implicit solution after normalizing the limiting map in the
variable being solved for to the identity. The parameters are retained. -/
theorem implicit_id [CompleteSpace E] [CompleteSpace H] {f : E × H → H}
    (hf : AnalyticAt ℝ f 0) (h₀ : ∀ᶠ y in 𝓝 0, f (0,y) = y) :
    ∃ g : E × H → H, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : E × H), f (p.1, g p) = p.2) ∧
      (∀ᶠ p in 𝓝 (0 : E × H), g (p.1, f p) = p.2) := by
  let L := fderiv ℝ f 0
  let A := ContinuousLinearMap.inr ℝ E H
  have hd : HasFDerivAt f L 0 := hf.differentiableAt.hasFDerivAt
  have hL : ∀ y, L (0,y) = y := by
    have h₁ := (show HasFDerivAt f L (A 0) by rwa [map_zero]).comp 0 A.hasFDerivAt
    have h₂ : HasFDerivAt (f ∘ A) (ContinuousLinearMap.id ℝ H) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq h₀
    exact fun y => DFunLike.congr_fun (h₁.unique h₂) y
  let F := fun p : E × H => (p.1, f p)
  have hF : AnalyticAt ℝ F 0 := (analytic_fst _).prod hf
  have hF₀ : F 0 = 0 := Prod.ext rfl h₀.self_of_nhds
  have hFd : HasFDerivAt F (triangular L hL).toContinuousLinearMap 0 :=
    hasFDerivAt_fst.prodMk hd
  obtain ⟨G, hG, hG₀, hi, hi'⟩ := analytic_inverse hF hFd
  rw [hF₀] at hG hG₀ hi
  refine ⟨fun p => (G p).2, (analytic_snd _).comp hG, by simp [hG₀], ?_, ?_⟩
  · filter_upwards [hi] with p hp
    have he : (G p).1 = p.1 := (Prod.mk.inj (show ((G p).1,f (G p)) = (p.1,p.2) from hp)).1
    rw [← he, Prod.mk.eta]
    exact congrArg Prod.snd hp
  · filter_upwards [hi'] with p hp
    exact congrArg Prod.snd hp

end

end Switching.Low
