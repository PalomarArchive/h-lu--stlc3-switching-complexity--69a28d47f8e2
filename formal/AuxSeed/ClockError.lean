module

public import AuxSeed.ClockIntegral

@[expose] public section

/-! Uniform relative clock error at every cut. The time estimate is
quadratic in the source duration and independent of the number of cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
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

def Accurate (F G : Pair) (φ : State → State) : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
    ∀ {b : State} (w : Trip F C 0 b), w.time ≤ δ →
    ∃ v : Trip G C (φ 0) (φ b), v.labels = w.labels ∧ |v.time-w.time| ≤ K*w.time^2

theorem Trip.time_error (w : Trip F C a b) (hω : Continuous ω)
    (h : w.On (fun q => |ω q-1| ≤ ε)) :
    |w.total (fun _ => ω) - w.time| ≤ w.time*ε := by
  have h₁ := w.total_mono (φ := fun _ _ => 1-ε) (ψ := fun _ => ω)
    (fun _ => continuous_const) (fun _ => hω)
    (h.imp fun _ hq _ _ => by linarith only [(abs_le.mp hq).1])
  have h₂ := w.total_mono (φ := fun _ => ω) (ψ := fun _ _ => 1+ε)
    (fun _ => hω) (fun _ => continuous_const)
    (h.imp fun _ hq _ _ => by linarith only [(abs_le.mp hq).2])
  rw [w.total_const] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem Transport.accurate (H : Transport F G φ ω r) (hr : 0 < r) (hω : ω 0 = 1)
    (hω' : ContDiffAt ℝ 1 ω 0) (hs : ∀ i, ContDiffAt ℝ 1 (F i) 0) :
    Accurate F G φ := by
  obtain ⟨K,S,hS,hK⟩ := hω'.exists_lipschitzOnWith
  obtain ⟨M,hM,hM'⟩ := act_small (fun i => (hs i).continuousAt)
  obtain ⟨s,hs',hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hS hM')
  let δ := min s r/(2*M)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨((K:ℝ)+1)*(2*M),δ,by positivity,hδ,?_⟩
  intro C hc b w ht
  have hs₁ : 2*M*w.time ≤ min s r := by
    rw [mul_comm (2*M)]
    exact (le_div_iff₀ (by positivity)).mp ht
  have hs₂ : w.On (fun q => ‖q‖ ≤ 2*M*w.time) := by
    rcases w.nonneg.eq_or_lt with he|he
    · cases w with
      | nil => simp [Trip.On,Trip.time]
      | cons _ p w => rw [Trip.time] at he; linarith only [he,p.pos,w.nonneg]
    have h₀ : ‖(0:State)‖+M*w.time < 2*M*w.time := by
      rw [norm_zero]; linarith only [mul_pos hM he]
    exact (w.stays hM.le (fun u hu q hq =>
      (hb (mem_closedBall_zero_iff.mpr (hq.trans (hs₁.trans (min_le_left _ _))))).2 u
        (hc hu)) h₀).imp fun _ hq => hq.le
  have h₁ := hs₂.imp fun _ hq => hq.trans (hs₁.trans (min_le_right _ _))
  obtain ⟨v,hv,hh⟩ := H.duration_trip w hc h₁
  refine ⟨v,hv,?_⟩
  rw [hh]
  have h₂ : w.On (fun q => |ω q-1| ≤ (K:ℝ)*(2*M*w.time)) := by
    refine hs₂.imp ?_
    intro q hq
    have hq' := (hb (mem_closedBall_zero_iff.mpr (hq.trans
      (hs₁.trans (min_le_left _ _))))).1
    have hq₀ := hK.norm_sub_le hq' (mem_of_mem_nhds hS)
    rw [sub_zero,hω,Real.norm_eq_abs] at hq₀
    exact hq₀.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  apply (w.time_error H.rate h₂).trans
  linarith only [mul_nonneg hM.le (sq_nonneg w.time)]

end ProofSeedSwitching.Two
