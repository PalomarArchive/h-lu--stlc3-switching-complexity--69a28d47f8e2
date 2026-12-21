module
public import MCSSStatementBase

public import ClockError

@[expose] public section

/-! The positive clock theorem for a *local* analytic change of
coordinates. Continuous extensions agree exactly on a ball near zero.
No path in the conclusion ever uses values of the extensions outside it. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

variable {φ : State → State} {ω : State → ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f : State → V}

theorem extend_near (h : AnalyticAt ℝ f 0) :
    ∃ g : State → V, Continuous g ∧ g =ᶠ[𝓝 (0:State)] f := by
  obtain ⟨d,hd,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.eventually_analyticAt
  let P : State → State := fun p => (d/max d ‖p‖) • p
  have hm (p : State) : 0 < max d ‖p‖ := lt_max_of_lt_left hd
  have hp : Continuous P := by
    exact (continuous_const.div (continuous_const.max continuous_norm)
      (fun p => (hm p).ne')).smul continuous_id
  have hq (p : State) : ‖P p‖ ≤ d := by
    unfold P
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hd.le (hm _).le)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (hm _)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
  refine ⟨f ∘ P,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro p
    exact (hh (mem_closedBall_zero_iff.mpr (hq p))).continuousAt.comp hp.continuousAt
  filter_upwards [Metric.closedBall_mem_nhds (0:State) hd] with p hp'
  simp [P,max_eq_left (mem_closedBall_zero_iff.mp hp'),hd.ne']

theorem transport_local {σ : State → State}
    (hσ : Continuous σ) (hs : σ =ᶠ[𝓝 (0:State)] φ)
    (hφ : AnalyticAt ℝ φ 0) (hω : AnalyticAt ℝ ω 0) (h₀ : ω 0 = 1)
    (he : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ φ p (F j p) = ω p • G j (φ p)) :
    ∃ (r : ℝ) (ω' : State → ℝ), 0 < r ∧ ω' 0 = 1 ∧ Transport F G σ ω' r ∧
      AnalyticAt ℝ ω' 0 ∧ ∀ p, ‖p‖ ≤ r → σ p = φ p := by
  obtain ⟨ω',ho,hv⟩ := extend_near hω
  have hb : ∀ᶠ q in 𝓝 (0:State), ω q ∈ Icc (1/2:ℝ) 2 :=
    hω.continuousAt.eventually_mem (Icc_mem_nhds (by norm_num [h₀]) (by norm_num [h₀]))
  have hh : ∀ᶠ q in 𝓝 (0:State), σ q = φ q ∧ ω' q = ω q ∧ ω q ∈ Icc (1/2:ℝ) 2 ∧
      DifferentiableAt ℝ σ q ∧ ∀ j, fderiv ℝ σ q (F j q) = ω q • G j (φ q) := by
    filter_upwards [hs,hv,hb,he,hs.fderiv (𝕜 := ℝ),
      (hφ.congr hs.symm).eventually_analyticAt] with q h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₆.differentiableAt,by rw [h₅]; exact h₄⟩
  obtain ⟨r,hr,hm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  have hT : Transport F G σ ω' r := by
    refine ⟨hσ,ho,?_,?_⟩
    · intro p hp
      obtain ⟨_,h,h₁,_⟩ := hm (mem_closedBall_zero_iff.mpr hp)
      rwa [h]
    intro u _ p t ht hd
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hm (mem_closedBall_zero_iff.mpr ht)
    have hu := h₃.hasFDerivAt.comp_hasDerivAt t hd
    rw [h₁,h₂]
    convert hu using 1
    simp only [act,map_add,map_smul,h₄,smul_add]
    rw [smul_comm (1-wt u),smul_comm (wt u)]
  exact ⟨r,ω',hr,hv.self_of_nhds.trans h₀,hT,hω.congr hv.symm,
    fun _ hp => (hm (mem_closedBall_zero_iff.mpr hp)).1⟩

theorem accurate_local (hf : ∀ j, AnalyticAt ℝ (F j) 0)
    (hφ : AnalyticAt ℝ φ 0) (hω : AnalyticAt ℝ ω 0) (h₀ : ω 0 = 1)
    (he : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ φ p (F j p) = ω p • G j (φ p)) :
    Accurate F G φ := by
  obtain ⟨σ,hσ,hs⟩ := extend_near hφ
  obtain ⟨r,ω',hr,hu,hT,ha,hm⟩ := transport_local hσ hs hφ hω h₀ he
  obtain ⟨K,δ,hK,hδ,ht⟩ := hT.accurate hr hu
    ha.contDiffAt (fun j => (hf j).contDiffAt)
  obtain ⟨d,hd,hs'⟩ := short_stays (fun j => (hf j).continuousAt) hr
  refine ⟨K,min δ d,hK,lt_min hδ hd,?_⟩
  intro C hc b w hw
  have hc' := hs' hc w (by simpa using hd.le) (hw.trans (min_le_right _ _))
  have hb' := hm _ hc'.right
  have h := ht hc w (hw.trans (min_le_left _ _))
  rw [hs.self_of_nhds,hb'] at h
  exact h

end Switching.Two
