module
public import MCSSStatementBase

/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted here from STLC3 (Superposition, IntegralDriver, Average, Evolution, ODEPath).
Only general analytic lemmas are retained. Imports and namespace changed.
-/
public import LowInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace Switching.Low

namespace Superposition

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (K : Type*) [TopologicalSpace K] [CompactSpace K]
  {n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G)

def liftMap : (Π _ : Fin n, C(K,E)) →ₘₗ[ℝ] C(K,G) where
  toFun f := ⟨fun x => A (fun i => f i x),
    A.cont.comp (continuous_pi (fun i => (f i).continuous))⟩
  map_update_add' f i g h := by
    ext x
    have he (v : C(K,E)) : (fun j => Function.update f i v j x) =
        Function.update (fun j => f j x) i (v x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, he, A.map_update_add]
  map_update_smul' f i c g := by
    ext x
    have he (v : C(K,E)) : (fun j => Function.update f i v j x) =
        Function.update (fun j => f j x) i (v x) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, he, A.map_update_smul, RingHom.id_apply]

lemma liftMap_bound (f : Fin n → C(K,E)) :
    ‖liftMap K A f‖ ≤ ‖A‖ * ∏ i, ‖f i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact (A.le_opNorm (fun i => f i x)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).norm_coe_le_norm x))
    (norm_nonneg _))

def lift (p : FormalMultilinearSeries ℝ E G) : FormalMultilinearSeries ℝ C(K,E) C(K,G) :=
  fun i => (liftMap K (p i)).mkContinuous _ (liftMap_bound K (p i))

lemma radius (p : FormalMultilinearSeries ℝ E G) : p.radius ≤ (lift K p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n =>
    (liftMap K (p n)).mkContinuous_norm_le (norm_nonneg _) (liftMap_bound K (p n)))

/-- Analytic pointwise substitution on a compact parameter space. Only the germ
of the original map is needed. The lifted map is defined by its power series. -/
theorem analytic [CompleteSpace G] {f : E → G} (hf : AnalyticAt ℝ f 0) :
    ∃ V : C(K,E) → C(K,G), AnalyticAt ℝ V 0 ∧
      ∀ᶠ q in 𝓝 (0 : C(K,E)), ∀ x, V q x = f (q x) := by
  obtain ⟨p, r, hp⟩ := hf
  have hR := hp.r_le.trans (radius K p)
  refine ⟨(lift K p).sum, ⟨_, _, (lift K p).hasFPowerSeriesOnBall (hp.r_pos.trans_le hR)⟩, ?_⟩
  filter_upwards [eball_mem_nhds (0 : C(K,E)) hp.r_pos] with q hq
  intro x
  have hx : q x ∈ eball (0 : E) r := by
    rw [mem_eball, edist_zero_right] at hq ⊢
    exact lt_of_le_of_lt (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (q.norm_coe_le_norm x)) hq
  have hs := (ContinuousMap.evalCLM ℝ (M := G) x).hasSum
    ((lift K p).hasSum (eball_subset_eball hR hq))
  have ht := hp.hasSum hx
  rw [zero_add] at ht
  exact hs.unique ht

end Superposition

abbrev UnitTime := Icc (0 : ℝ) 1

namespace Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extPath (q : C(UnitTime,E)) (t : ℝ) := q (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
lemma extPath_cont (q : C(UnitTime,E)) : Continuous (extPath q) :=
  q.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] in
lemma extPath_int (q : C(UnitTime,E)) : IntervalIntegrable (extPath q) volume 0 1 :=
  (extPath_cont q).intervalIntegrable _ _

end Average

lemma analytic_scale_first {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : E) :
    AnalyticAt ℝ (fun p : ℝ × H => (p.1 • A, p.2)) 0 :=
  ((analytic_fst _).smul analyticAt_const).prod (analytic_snd _)

lemma scale_first_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] (A : E) : ((0 : ℝ) • A, (0 : H)) = (0 : E × H) := by simp

def finish : UnitTime := ⟨1, right_mem_Icc.mpr zero_le_one⟩

namespace LocalODE
open Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {x : E} {q : C(UnitTime,E)}

def primitivePath (p : C(UnitTime,E)) : C(UnitTime,E) where
  toFun s := ∫ t in (0:ℝ)..s.val, extPath p t
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_interval' (extPath_int p) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact h.domRestrict

def primLinear : C(UnitTime,E) →ₗ[ℝ] C(UnitTime,E) where
  toFun := primitivePath
  map_add' p q := by
    ext s : 1
    exact intervalIntegral.integral_add ((extPath_cont p).intervalIntegrable 0 s.val)
      ((extPath_cont q).intervalIntegrable _ _)
  map_smul' c p := by
    ext s : 1
    exact intervalIntegral.integral_smul c (extPath p)

def primOp : C(UnitTime,E) →L[ℝ] C(UnitTime,E) :=
  primLinear.mkContinuous 1 (by
    intro p
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s.val)
      (f := extPath p) (fun _ _ => p.norm_coe_le_norm _)).trans ?_
    rw [sub_zero,abs_of_nonneg s.property.1,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) s.property.2)

def Integral (F : E → E) (T : ℝ) (x : E) (q : C(UnitTime,E)) :=
  ∀ s : UnitTime, q s = x + T • ∫ r in (0:ℝ)..s.val, F (extPath q r)

/-- Signed autonomous trajectories, including uniqueness in a
neighbourhood of the constant zero path. -/
structure Solver (F : E → E) where
  run : ℝ × E → C(UnitTime,E)
  regular : AnalyticAt ℝ run 0
  start : run 0 = 0
  solves : ∀ᶠ p in 𝓝 (0 : ℝ × E), Integral F p.1 p.2 (run p)
  unique : ∀ᶠ z in 𝓝 (0 : ℝ × C(UnitTime,E)), ∀ x, Integral F z.1 x z.2 → run (z.1,x) = z.2

variable [CompleteSpace E]

theorem solver (hF : AnalyticAt ℝ F 0) : Nonempty (Solver F) := by
  obtain ⟨V,hV,hv⟩ := Superposition.analytic UnitTime hF
  obtain ⟨S,hS,h₀,hs,hu⟩ := OperatorEquation.solve hV
  let L : E →L[ℝ] C(UnitTime,E) := ContinuousLinearMap.const ℝ UnitTime
  let R := fun p : ℝ × E => (p.1 • (primOp (E := E)),L p.2)
  have hR : AnalyticAt ℝ R 0 :=
    ((analytic_fst _).comp (analytic_scale_first _)).prod ((L.analyticAt _).comp (analytic_snd _))
  have hR₀ : R 0 = 0 := by simpa only [R,Prod.fst_zero,Prod.snd_zero,map_zero] using
    (scale_first_zero (H := C(UnitTime,E)) (primOp (E := E)))
  have hA : AnalyticAt ℝ (S ∘ R) 0 := hS.comp_of_eq hR hR₀
  have hA₀ : (S ∘ R) 0 = 0 := by simp [hR₀,h₀]
  have hq : ∀ᶠ p in 𝓝 (0 : C(UnitTime,E)), ∀ s : UnitTime,
      primOp (V p) s = ∫ t in (0:ℝ)..s.val, F (extPath p t) := by
    filter_upwards [hv] with p hp s
    change (∫ t in (0:ℝ)..s.val, extPath (V p) t) = _
    simp only [extPath,hp]
  refine ⟨⟨_,hA,hA₀,?_,?_⟩⟩
  · have ht := hR.continuousAt.tendsto
    have ht' := hA.continuousAt.tendsto
    rw [hR₀] at ht
    rw [hA₀] at ht'
    filter_upwards [ht.eventually hs,ht'.eventually hq] with p hp he s
    rw [← he]
    exact DFunLike.congr_fun hp s
  let W := fun z : ℝ × C(UnitTime,E) => (z.1 • (primOp (E := E)),z.2)
  have hw : Tendsto W (𝓝 0) (𝓝 0) := by
    have he : W 0 = 0 := scale_first_zero (H := C(UnitTime,E)) (primOp (E := E))
    have ht := (show AnalyticAt ℝ W 0 from analytic_scale_first _).continuousAt.tendsto
    rwa [he] at ht
  filter_upwards [hw.eventually hu,continuousAt_snd.tendsto.eventually hq] with z hz hq x hx
  have he : L x = z.2 - (z.1 • primOp) (V z.2) := by
    ext s : 1
    change x = z.2 s - z.1 • primOp (V z.2) s
    rw [hq,hx,add_sub_cancel_right]
  change S (z.1 • primOp,L x) = _
  rw [he]
  exact hz

end LocalODE

end Switching.Low
