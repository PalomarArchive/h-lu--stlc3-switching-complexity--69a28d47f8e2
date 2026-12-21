module
public import MCSSStatementBase

public import PaperCoordinates

@[expose] public section

/-! Extend a germ tangent to the identity to a homeomorphism fixing
the vertical axis. The extension only provides total continuous maps
for the clock interface. Differential equations are used locally. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
open scoped NNReal

theorem extend_chart (h : Affine.Flow.Tangent φ) (hξ : Affine.Flow.Tangent ξ)
    (ha : ∀ᶠ z in 𝓝 (0:ℝ), φ (0,0,z) = (0,0,z))
    (hi : ∀ᶠ p in 𝓝 (0:State), φ (ξ p) = p) :
    ∃ e : State ≃ₜ State, (∀ z, e (0,0,z) = (0,0,z)) ∧
      ⇑e =ᶠ[𝓝 (0:State)] φ ∧ ⇑e.symm =ᶠ[𝓝 (0:State)] ξ := by
  obtain ⟨s,hs,ho,hf⟩ := h.strict.approximates_deriv_on_open_nhds
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hs)
  obtain ⟨t,ht,ht'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  let r := min d t
  have hr : 0 < r := lt_min hd ht
  let b : ℝ → ℝ := fun x => max (-r) (min x r)
  let P : State → State := fun p => (b p.1,b p.2.1,b p.2.2)
  have hb : LipschitzWith 1 b := (LipschitzWith.id.min_const r).const_max _
  have hb₁ (x : ℝ) : |b x| ≤ r :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hb₂ {x : ℝ} (hx : |x| ≤ r) : b x = x := by
    simp only [b,min_eq_left (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have hP (p : State) : P p ∈ s :=
    hd' (mem_closedBall_zero_iff.mpr ((show ‖P p‖ ≤ r from
      box.mpr ⟨hb₁ _,hb₁ _,hb₁ _⟩).trans (min_le_left _ _)))
  have hL : LipschitzWith 1 P := by
    have h₁ : LipschitzWith 1 (fun p : State => b p.1) := by
      convert! hb.comp (show LipschitzWith 1 (fun p : State => p.1) from LipschitzWith.prod_fst) using 1
      simp
    have h₂ : LipschitzWith 1 (fun p : State => b p.2.1) :=
      by
        convert! hb.comp (LipschitzWith.prod_fst.comp (show LipschitzWith 1 (fun p : State => p.2) from LipschitzWith.prod_snd)) using 1
        simp
    have h₃ : LipschitzWith 1 (fun p : State => b p.2.2) :=
      by
        convert! hb.comp (LipschitzWith.prod_snd.comp (show LipschitzWith 1 (fun p : State => p.2) from LipschitzWith.prod_snd)) using 1
        simp
    simpa only [max_self] using h₁.prodMk (h₂.prodMk h₃)
  let L := ContinuousLinearEquiv.refl ℝ State
  let K := ‖(L.symm : State →L[ℝ] State)‖₊⁻¹ / 2
  let σ : State → State := fun p => p+(φ (P p)-P p)
  have hσ : ApproximatesLinearOn σ (L : State →L[ℝ] State) univ K := by
    intro x _ y _
    have he : σ x - σ y - (x-y) = φ (P x)-φ (P y)-(P x-P y) := by unfold σ; abel
    change ‖σ x - σ y - (x-y)‖ ≤ (K:ℝ)*‖x-y‖
    rw [he]
    apply (hf (P x) (hP x) (P y) (hP y)).trans
    exact mul_le_mul_of_nonneg_left (by simpa using hL.norm_sub_le x y) (by positivity)
  have hc : Subsingleton State ∨ K < ‖(L.symm : State →L[ℝ] State)‖₊⁻¹ :=
    L.subsingleton_or_nnNorm_symm_pos.imp id fun hp => NNReal.half_lt_self (by positivity)
  let e := hσ.toHomeomorph σ hc
  have hl : ⇑e =ᶠ[𝓝 (0:State)] φ := by
    filter_upwards [Metric.closedBall_mem_nhds (0:State) hr] with p hp
    obtain ⟨ha,hb,hc⟩ := box.mp (mem_closedBall_zero_iff.mp hp)
    have he : P p = p := by simp [P,hb₂ ha,hb₂ hb,hb₂ hc]
    change σ p = φ p
    simp [σ,he]
  refine ⟨e,?_,hl,?_⟩
  · intro z
    have hz : b z ∈ closedBall (0:ℝ) t :=
      mem_closedBall_zero_iff.mpr ((hb₁ z).trans (min_le_right _ _))
    have h₀ : b 0 = 0 := hb₂ (by simpa using hr.le)
    change σ (0,0,z) = (0,0,z)
    have hh : φ (0,0,b z) = (0,0,b z) := ht' hz
    simp [σ,P,h₀,hh]
  filter_upwards [hi,hξ.tends.eventually hl] with p hp he
  exact e.symm_apply_eq.mpr (he.trans hp).symm


theorem make_chart
    (hF : ∀ j, AnalyticAt ℝ (F j) 0) (hM : ∀ j, AnalyticAt ℝ (M j) 0)
    (h : Affine.Flow.Tangent φ) (hξ : Affine.Flow.Tangent ξ)
    (ha : ∀ᶠ z in 𝓝 (0:ℝ), φ (0,0,z) = (0,0,z))
    (hi : ∀ᶠ p in 𝓝 (0:State), φ (ξ p) = p)
    (ho : AnalyticAt ℝ ω 0) (hu : ω 0 = 1)
    (hf : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ φ p (F j p) = ω (φ p) • M j (φ p))
    (hr : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ ξ p (ω p • M j p) = F j (ξ p)) :
    ∃ C : Chart F M, Two.Tangent C.out ∧ C.out =ᶠ[𝓝 (0:State)] φ ∧
      C.back =ᶠ[𝓝 (0:State)] ξ := by
  obtain ⟨e,h₁,h₂,h₃⟩ := extend_chart h hξ ha hi
  have ha' : AnalyticAt ℝ (ω ∘ φ) 0 :=
    AnalyticAt.comp (g := ω) (f := φ) (by rw [h.zero]; exact ho) h.analytic
  obtain ⟨d,w,hd,hw,ht,_⟩ := transport_local e.continuous h₂ h.analytic ha'
    (by simp [h.zero,hu]) (F := F) (G := M) hf
  have hi' : AnalyticAt ℝ (fun q => (ω q)⁻¹) 0 := ho.inv (by simp [hu])
  have he : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ ξ p (M j p) = (ω p)⁻¹ • F j (ξ p) := by
    filter_upwards [hr,ho.continuousAt.eventually_ne (by simp [hu] : ω 0 ≠ 0)] with q hq hn
    intro j
    rw [← hq j,map_smul,inv_smul_smul₀ hn]
  obtain ⟨r,v,hr',hv,ht',_⟩ := transport_local e.symm.continuous h₃ hξ.analytic hi'
    (by simp [hu]) (F := M) (G := F) he
  exact ⟨⟨e,e.symm,e.symm_apply_apply,h₁,(h.analytic.congr h₂.symm).contDiffAt,
    fun j => (hF j).contDiffAt,fun j => (hM j).contDiffAt,
    ⟨d,w,hd,hw,ht⟩,⟨r,v,hr',hv,ht'⟩⟩,h.deriv.congr_of_eventuallyEq h₂,h₂,h₃⟩

end Switching.Two.Paper
