module
public import MCSSStatementBase

public import VariationEquation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Equivalence of the path equation and actual positive-time solutions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Two.Variation
open Set Filter Metric MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


variable {f : ℝ × E → E} {g : ℝ → E} {x : E} {s h : ℝ} {y : Curve E}

theorem reference (hc : ∀ p, AnalyticAt ℝ f (s,p))
    (h₀ : g 0 = x) (hg : ∀ t, HasDerivAt g (f (s,g t)) t) (h : ℝ) :
    ∃ y : Curve E, equation f ((s,x,h),y) = 0 := by
  have h₁ (t : ℝ) : HasDerivAt (fun u => g (h*u)) (h • f (s,g (h*t))) t := by
    simpa only [Function.comp_def,mul_one] using (hg (h*t)).scomp t ((hasDerivAt_id' t).const_mul h)
  let y : Curve E := ⟨fun i => g (h*i), (continuous_iff_continuousAt.mpr
    fun t => (h₁ t).continuousAt).comp continuous_subtype_val⟩
  let z : Domain E := ((s,x,h),y)
  let A := along f (input z)
  have he {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : extend A t = f (s,g (h*t)) := by
    rw [extend_eq A ht]
    exact along_eq (x := input z) (fun i => (hc _).continuousAt) _
  refine ⟨y,?_⟩
  apply ContinuousMap.ext
  intro i
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (i : ℝ)) :
      HasDerivAt (fun u => g (h*u)) (h • extend A t) t := by
    rw [uIcc_of_le i.property.1] at ht
    rw [he ((Icc_subset_Icc_right i.property.2) ht)]
    exact h₁ t
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun u => h • extend A u) hd
    ((continuous_const.smul (extend_cont A)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul,mul_zero,h₀] at hf
  change g (h*i)-x-h • total A i = 0
  exact sub_eq_zero.mpr hf.symm

def last : UnitTime := ⟨1,zero_le_one,le_rfl⟩

theorem actual (hh : 0 < h) (ha : ∀ i, AnalyticAt ℝ f (s,y i))
    (he : equation f ((s,x,h),y) = 0) :
    ∃ G : ℝ → E, G 0 = x ∧ G h = y last ∧
      ∀ t ∈ Icc 0 h, HasDerivAt G (f (s,G t)) t := by
  let z : Domain E := ((s,x,h),y)
  let A := along f (input z)
  let G := fun t : ℝ => x + h • total A (t/h)
  have eq (i : UnitTime) : x + h • total A i = y i := by
    have hh' := congrArg (fun v : Curve E => v i) (sub_eq_zero.mp he)
    change y i-x = h • total A i at hh'
    rw [← hh']
    abel
  refine ⟨G,by simp [G,total],by simpa [G,hh.ne',last] using eq last,?_⟩
  intro t ht
  have hm : t/h ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hh.le,(div_le_one hh).mpr ht.2⟩
  have hd := (((total_deriv A (t/h)).scomp t ((hasDerivAt_id' t).div_const h)).const_smul h).const_add x
  apply hd.congr_deriv
  rw [smul_smul,mul_one_div,div_self hh.ne',one_smul,extend_eq A hm]
  have ha' := along_eq (x := input z) (f := f) (fun i => (ha i).continuousAt) ⟨t/h,hm⟩
  change A ⟨t/h,hm⟩ = f (s,G t)
  rw [ha',input_apply]
  exact congrArg (fun a => f (s,a)) (eq ⟨t/h,hm⟩).symm


theorem local_endpoint (hh : 0 < h) (hc : ∀ p, AnalyticAt ℝ f (s,p))
    (h₀ : g 0 = x) (hg : ∀ t, HasDerivAt g (f (s,g t)) t)
    (hn : ∀ y : Curve E,
      let A := step (pointwise (x := input ((s,x,h),y)) (f := f) (fun _ => hc _)) h
      ∀ v, A (A (A v)) = 0) :
    ∃ (Φ : Param E → E) (B : Param E →L[ℝ] E), HasStrictFDerivAt Φ B (s,x,h) ∧
      ∀ᶠ q in 𝓝 (s,x,h), 0 < q.2.2 ∧ ∃ G : ℝ → E,
        G 0 = q.2.1 ∧ G q.2.2 = Φ q ∧
        ∀ t ∈ Icc 0 q.2.2, HasDerivAt G (f (q.1,G t)) t := by
  obtain ⟨y,hy⟩ := reference hc h₀ hg h
  obtain ⟨Y,B,hY,_,hs⟩ := solve (z := ((s,x,h),y)) (f := f) (fun _ => hc _) hy (hn y)
  let P := ContinuousMap.evalCLM ℝ (M := E) last
  refine ⟨fun q => Y q last,_,P.hasStrictFDerivAt.comp _ hY,?_⟩
  have ht : ∀ᶠ q : Param E in 𝓝 (s,x,h), 0 < q.2.2 :=
    (continuous_snd.snd.continuousAt (x := (s,x,h))).tendsto.eventually (lt_mem_nhds hh)
  filter_upwards [hs,ht] with q hq ht
  exact ⟨ht,actual ht hq.2 hq.1⟩

end Switching.Two.Variation
