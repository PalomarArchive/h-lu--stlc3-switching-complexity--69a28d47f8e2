module
public import MCSSStatementBase

public import LowShort

@[expose] public section

/-! Signed times parametrize the local analytic flow. Only the two positive-duration arc lemmas below are used to concatenate words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b : E} {f : E → E} {i : ι} {t T S : ℝ} {k m : ℕ}

variable [CompleteSpace E]

open LocalODE

open Classical in
def flow (f : E → E) (p : ℝ × E) : E :=
  if h : AnalyticAt ℝ f 0 then (solver h).some.endAt p else p.2

lemma flow_eq (h : AnalyticAt ℝ f 0) : flow f = (solver h).some.endAt := by
  funext p
  simp only [flow,dite_eq_left h]

lemma flow_analytic (h : AnalyticAt ℝ f 0) : AnalyticAt ℝ (flow f) 0 := by
  rw [flow_eq h]
  exact Solver.analytic _

lemma flow_start (h : AnalyticAt ℝ f 0) : ∀ᶠ x in 𝓝 (0:E), flow f (0,x) = x := by
  rw [flow_eq h]
  exact Solver.starts _

lemma flow_zero (h : AnalyticAt ℝ f 0) : flow f 0 = 0 :=
  (flow_start h).self_of_nhds

lemma flow_lim (h : AnalyticAt ℝ f 0) : Tendsto (flow f) (𝓝 0) (𝓝 0) := by
  simpa only [flow_zero h] using (flow_analytic h).continuousAt.tendsto

lemma flow_deriv (h : AnalyticAt ℝ f 0) : ∀ᶠ p in 𝓝 (0:ℝ × E),
    HasDerivAt (fun t => flow f (t,p.2)) (f (flow f p)) p.1 := by
  rw [flow_eq h]
  exact Solver.deriv _ h

lemma flow_initial (h : AnalyticAt ℝ f 0) :
    HasDerivAt (fun t => flow f (t,0)) (f 0) 0 := by
  simpa only [flow_zero h,Prod.fst_zero,Prod.snd_zero] using (flow_deriv h).self_of_nhds

lemma flow_still (h : AnalyticAt ℝ f 0) (hf : f 0 = 0) :
    ∀ᶠ t in 𝓝 0, flow f (t,0) = 0 := by
  rw [flow_eq h]
  let D := (solver h).some
  have he : Tendsto (fun t : ℝ => (t,(0:C(UnitTime,E)))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [he.eventually D.unique] with t ht
  have hh : Integral f t (0:E) 0 := by intro s; simp [Average.extPath,hf]
  change D.run (t,0) finish = 0
  rw [ht _ hh]
  rfl

lemma flow_tangent (h : AnalyticAt ℝ f 0) (p : ℝ × E) :
    fderiv ℝ (flow f) 0 p = p.1 • f 0 + p.2 := by
  let A := fderiv ℝ (flow f) 0
  have hd : HasFDerivAt (flow f) A 0 := (flow_analytic h).differentiableAt.hasFDerivAt
  have h₁ : A (1,0) = f 0 :=
    (hd.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0:E))) rfl).unique
      (flow_initial h)
  let B := ContinuousLinearMap.inr ℝ ℝ E
  have h₂ : A (0,p.2) = p.2 := by
    have hb : HasFDerivAt (flow f ∘ B) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq (flow_start h)
    exact DFunLike.congr_fun (((show HasFDerivAt (flow f) A (B 0) by
      rw [map_zero]; exact hd).comp 0 B.hasFDerivAt).unique hb) p.2
  change A p = _
  calc
    _ = A (p.1 • ((1:ℝ),(0:E)) + (0,p.2)) := by simp
    _ = _ := by rw [map_add,map_smul,h₁,h₂]

lemma flow_forward (h : AnalyticAt ℝ f 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × E), 0 < p.1 → ∃ s : Arc f p.2 (flow f p), s.h = p.1 := by
  obtain ⟨r,hr,he⟩ := box (flow_deriv h)
  filter_upwards [closedBall_mem_nhds (0:ℝ × E) hr, continuousAt_snd.tendsto.eventually
    (flow_start h)] with p hp hs ht
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hp
  refine ⟨⟨p.1,ht,fun u => flow f (u,p.2),hs,rfl,?_⟩,rfl⟩
  intro u hu
  exact (he u p.2 (by rw [abs_of_nonneg hu.1]; exact hu.2.trans (le_trans
    (le_abs_self _) hp.1)) hp.2).hasDerivWithinAt

lemma flow_back (h : AnalyticAt ℝ f 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × E), p.1 < 0 → ∃ s : Arc f (flow f p) p.2, s.h = -p.1 := by
  obtain ⟨r,hr,he⟩ := box (flow_deriv h)
  filter_upwards [closedBall_mem_nhds (0:ℝ × E) hr, continuousAt_snd.tendsto.eventually
    (flow_start h)] with p hp hs ht
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hp
  refine ⟨⟨-p.1,neg_pos.mpr ht,fun u => flow f (u+p.1,p.2),by simp,
    by simpa using hs,?_⟩,rfl⟩
  intro u hu
  have hu' : |u+p.1| ≤ r := by
    rw [abs_of_neg ht] at hp
    exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hd := he (u+p.1) p.2 hu' hp.2
  simpa only [Function.comp_def,id_eq,one_smul] using
    (hd.scomp u ((hasDerivAt_id _).add_const p.1)).hasDerivWithinAt (s := Icc 0 (-p.1))

lemma positive_cover (hV : Regular V) (i : ι) (hT : 0 < T)
    (hh : ∀ᶠ x in 𝓝 0, Short V (T/2) k x) :
    (0:E) ∈ interior (reachable V T (k+1)) := by
  have he := ((flow_lim (hV i)).eventually hh).and (flow_back (hV i))
  obtain ⟨r,hr,hb⟩ := box he
  let d := min r (T/4)
  have hd : 0 < d := lt_min hr (by positivity)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [closedBall_mem_nhds (0:E) hr] with x hx
  obtain ⟨hw,ha⟩ := hb (-d) x (by rw [abs_neg,abs_of_pos hd]; exact min_le_left _ _)
    (mem_closedBall_zero_iff.mp hx)
  obtain ⟨s,hs⟩ := ha (neg_neg_of_pos hd)
  have ht : s.h < T/2 := by
    change s.h = - -d at hs
    linarith [show d ≤ T/4 from min_le_right _ _]
  simpa only [add_halves] using hw.add s ht

end Switching.Low

