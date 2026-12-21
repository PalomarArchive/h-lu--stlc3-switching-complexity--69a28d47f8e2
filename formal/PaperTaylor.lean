module
public import MCSSStatementBase

public import PaperCenter

@[expose] public section

/-! Joint analytic Taylor coefficients in the transverse error. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


variable {A : Plane → ℝ}

theorem divide_transverse (ha : AnalyticAt ℝ A 0) :
    ∃ B : Plane → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ q in 𝓝 (0:Plane),
      A q = A (q.1,0)+q.2*B q := by
  let L : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hl : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro q
    rw [one_mul]
    exact norm_prod_le_iff.mpr ⟨norm_fst_le q,by change ‖(0:ℝ)‖ ≤ ‖q‖; simp⟩
  have he : ‖((0,1):Plane)‖ ≤ 1 := by simp
  have hx (p : Plane) : p-L p = p.2 • ((0,1):Plane) := by ext <;> simp [L]
  exact AnalyticDivision.factor ha hl he hx

theorem transverse_taylor (ha : AnalyticAt ℝ A 0) :
    ∃ C : Plane → ℝ, AnalyticAt ℝ C 0 ∧ ∀ᶠ q in 𝓝 (0:Plane),
      A q = A (q.1,0)+q.2*deriv (fun e => A (q.1,e)) 0+q.2^2*C q := by
  obtain ⟨B,hB,hb⟩ := divide_transverse ha
  obtain ⟨C,hC,hc⟩ := divide_transverse hB
  have ht : Tendsto (fun q : Plane => (q.1,(0:ℝ))) (𝓝 (0:Plane)) (𝓝 (0:Plane)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hc,ht.eventually hb.eventually_nhds,
    ht.eventually hB.eventually_analyticAt] with q he hf hm hn
  have hs : Tendsto (fun e : ℝ => (q.1,e)) (𝓝 0) (𝓝 (q.1,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu : (fun e => A (q.1,e)) =ᶠ[𝓝 (0:ℝ)] fun e => A (q.1,0)+e*B (q.1,e) :=
    hs.eventually hm
  have hd : deriv (fun e => A (q.1,e)) 0 = B (q.1,0) := by
    rw [hu.deriv_eq]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul (de_deriv hn)).const_add (A (q.1,0))).deriv
  rw [hd,he,hf]
  ring

theorem shifted_taylor (ha : AnalyticAt ℝ (Function.uncurry H) 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    ∃ C : Plane → ℝ, AnalyticAt ℝ C 0 ∧ ∀ᶠ q in 𝓝 (0:Plane),
      H q.1 (ψ q.1+q.2) = H q.1 (ψ q.1)+q.2*deriv (H q.1) (ψ q.1)+q.2^2*C q := by
  have hx : AnalyticAt ℝ (@Prod.fst ℝ ℝ) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hy : AnalyticAt ℝ (@Prod.snd ℝ ℝ) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hp' : AnalyticAt ℝ (fun q : Plane => ψ q.1) 0 :=
    AnalyticAt.comp (f := @Prod.fst ℝ ℝ) hp hx
  let A : Plane → ℝ := fun q => H q.1 (ψ q.1+q.2)
  have hh : AnalyticAt ℝ A 0 :=
    AnalyticAt.comp (g := Function.uncurry H) (f := fun q : Plane => (q.1,ψ q.1+q.2))
      (by simp [hz]; exact ha) (hx.prod (hp'.add hy))
  obtain ⟨C,hC,hc⟩ := transverse_taylor hh
  have ht : Tendsto (fun q : Plane => (q.1,ψ q.1)) (𝓝 (0:Plane)) (𝓝 (0:Plane)) := by
    simpa [hz] using! (hx.prod hp').continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,ht.eventually ha.eventually_analyticAt] with q hq hh'
  have hd : DifferentiableAt ℝ (H q.1) (ψ q.1) := (de_deriv hh').differentiableAt
  have hs : deriv (fun e => A (q.1,e)) 0 = deriv (H q.1) (ψ q.1) := by
    simpa only [mul_one] using! (hd.hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).const_add (ψ q.1)) (by simp)).deriv
  rw [hs] at hq
  simpa only [A,add_zero] using hq


theorem Data.decompose (D : Data g H ψ k c ν ν₁ β d)
    (ha : AnalyticAt ℝ (Function.uncurry H) 0) :
    ∃ (A B : ℝ → ℝ) (C : Plane → ℝ), AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      AnalyticAt ℝ C 0 ∧ A 0 = -d ∧ C 0 = β ∧
      ∀ᶠ q in 𝓝 (0:Plane), H q.1 (ψ q.1+q.2) =
        q.1^(2*k)*A q.1+q.1^(k+1)*q.2*B q.1+q.2^2*C q := by
  obtain ⟨C,hC,hc⟩ := shifted_taylor ha D.curve D.origin.1
  obtain ⟨a,ha',he⟩ := D.value
  obtain ⟨b,hb,hf⟩ := D.minimum
  let A := fun x => -d+x*a x
  have hh : ∀ᶠ q in 𝓝 (0:Plane), H q.1 (ψ q.1+q.2) =
      q.1^(2*k)*A q.1+q.1^(k+1)*q.2*b q.1+q.2^2*C q := by
    have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
    filter_upwards [hc,ht.eventually he,ht.eventually hf] with q hq hh hi
    rw [hq,hh,hi,id_eq,pow_succ q.1 (2*k)]
    unfold A
    ring
  refine ⟨A,b,C,by unfold A; fun_prop,hb,hC,by simp [A],?_,hh⟩
  have ht : Tendsto (fun e : ℝ => ((0:ℝ),e)) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm : AnalyticAt ℝ (fun e => C (0,e)) 0 :=
    AnalyticAt.comp (f := fun e => ((0:ℝ),e)) hC (analyticAt_const.prod analyticAt_id)
  have hl : ∀ᶠ e in 𝓝 (0:ℝ), H 0 e = e^2*C (0,e) := by
    have hk := D.order
    filter_upwards [ht.eventually hh] with e hq
    simpa [D.origin.1,zero_pow (by omega : 2*k ≠ 0)] using hq
  have hd : deriv (deriv (H 0)) 0 = 2*C 0 := second_of_square hm hl
  linarith only [hd,D.curvature]

end Switching.Two.Paper
