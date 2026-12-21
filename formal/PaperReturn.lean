module
public import MCSSStatementBase

public import PaperDrift
public import ClockLimit

@[expose] public section

/-! Time changes and the physical endpoint correction on the return
section of the signed chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


def SectionLaw (ξ : State → State) : Prop :=
  ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ ∀ᶠ q in 𝓝 (0:Plane),
    ξ (0,q.1,q.2) = (0,q.1,q.2+f q.1)

theorem SectionLaw.bound (h : SectionLaw ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (0:State), p.1 = 0 →
      ξ p = (0,p.2.1,(ξ p).2.2) ∧ |(ξ p).2.2-p.2.2| ≤ K*|p.2.1| := by
  obtain ⟨f,hf,h₀,he⟩ := h
  obtain ⟨K,S,hS,hK⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun p : State => p.2) (𝓝 0) (𝓝 (0:Plane)) := continuousAt_snd.tendsto
  have hu : Tendsto (fun p : State => p.2.1) (𝓝 0) (𝓝 (0:ℝ)) :=
    (py.continuous.continuousAt (x := 0)).tendsto
  refine ⟨K,by positivity,?_⟩
  filter_upwards [ht.eventually he,hu.eventually hS] with p hp hq hx
  obtain ⟨x,y,z⟩ := p
  change x = 0 at hx
  subst x
  change ξ (0,y,z) = (0,y,z+f y) at hp
  rw [hp]
  simpa [h₀] using hK.norm_sub_le hq (mem_of_mem_nhds hS)

theorem Normal.center_clocks (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) (hf : ∀ j, AnalyticAt ℝ (F j) 0) :
    Accurate F (centered M ψ) (slide (-ψ) ∘ φ) ∧
    Accurate (centered M ψ) F (ξ ∘ slide ψ) := by
  have hs := D.slides
  have hc : AnalyticAt ℝ (ω ∘ slide ψ) 0 :=
    AnalyticAt.comp (by rw [hs.1.zero]; exact N.clock) hs.1.analytic
  have hz : (ω ∘ slide ψ) 0 = 1 := by simp [hs.1.zero,N.unit]
  constructor
  · have ha := (hs.2.seq N.out)
    have h₁ := AnalyticAt.comp (g := ω ∘ slide ψ) (f := slide (-ψ) ∘ φ)
      (by rw [ha.zero]; exact hc) ha.analytic
    exact accurate_local hf ha.analytic h₁ (by rw [Function.comp_apply,ha.zero,hz]) (N.forward D)
  refine accurate_local (D.center_smooth N.smooth) (N.back.seq hs.1).analytic
    (hc.inv (by rw [hz]; exact one_ne_zero)) (by simp [hs.1.zero,N.unit]) ?_
  filter_upwards [N.backward D,hc.continuousAt.eventually_ne (by rw [hz]; exact one_ne_zero)]
    with p he hp
  intro j
  rw [← he j,map_smul,Pi.inv_apply,inv_smul_smul₀ hp]


theorem Normal.returning (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) (hf : ∀ j, AnalyticAt ℝ (F j) 0)
    (hc : SectionLaw ξ) (i : Kind) : ReturnTransfer (centered M ψ) F i := by
  obtain ⟨P,hP,hp⟩ := hc.bound
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  obtain ⟨δ,hδ,hd⟩ := short_stays (fun j => (D.center_smooth N.smooth j).continuousAt) hr
  obtain ⟨K,t,hK,ht,hk⟩ := (N.center_clocks D hf).2
  refine ⟨K+P,min t δ,by positivity,lt_min ht hδ,?_⟩
  intro w hw _
  let p : State := (0,w.e,w.z)
  have hb : ‖p‖ ≤ r :=
    (hd i.pc w.trip (by simpa using hδ.le) (hw.trans (min_le_right _ _))).right
  obtain ⟨h₁,h₂⟩ := hr' (mem_closedBall_zero_iff.mpr hb) rfl
  have hs : (ξ ∘ slide ψ) p = (0,w.e,(ξ p).2.2) := by
    simpa [slide,p,D.origin.1] using h₁
  have ha : (ξ ∘ slide ψ) 0 = 0 := (N.back.seq D.slides.1).zero
  have he : ∃ v : Trip F i.allows ((ξ ∘ slide ψ) 0) ((ξ ∘ slide ψ) p),
      v.labels = w.trip.labels ∧ |v.time-w.trip.time| ≤ K*w.trip.time^2 :=
    hk i.pc w.trip (hw.trans (min_le_left _ _))
  rw [ha,hs] at he
  obtain ⟨v,hv,hv'⟩ := he
  exact ⟨⟨_,_,v⟩,hv,hv'.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hP) (sq_nonneg _)),rfl,
    h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (abs_nonneg _))⟩

end Switching.Two.Paper
