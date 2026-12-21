module
public import MCSSStatementBase

public import ClockModels

@[expose] public section

/-! Transfer a small horizontal return to the original coordinates.
The error in height is bounded by the final transverse error. -/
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
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

variable {S : Shear}

theorem RealCopy.labels {w : Trip (scalar F) i.allows 0 0} {v : ReturnWord F i}
    (h : RealCopy w v) : w.labels = v.trip.labels := by
  obtain ⟨_,_,h₁,h₂⟩ := h
  exact h₁.labels_eq.trans h₂.labels_eq.symm

theorem Shear.correction (S : Shear) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ e : ℝ, |e| ≤ δ → |S.P 0 e| ≤ K*|e| := by
  obtain ⟨K,hK,h⟩ := near_linear S.cp.contDiffAt S.P0
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨K,δ,hK,hδ,?_⟩
  intro e he
  have hh : ‖((0:ℝ),e)‖ = |e| := by simp [Prod.norm_def,abs_nonneg]
  have h₀ := hb (mem_closedBall_zero_iff.mpr (hh.le.trans he))
  change |S.P 0 e| ≤ K*‖((0:ℝ),e)‖ at h₀
  rw [hh] at h₀
  exact h₀

theorem Clocks.returning (h : Clocks G F S) (i : Kind) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ w : ReturnWord F i, w.trip.time ≤ δ → |w.e| ≤ δ →
      ∃ v : ReturnWord G i, v.trip.labels = w.trip.labels ∧
        |v.trip.time - w.trip.time| ≤ K*w.trip.time^2 ∧ v.e = w.e ∧ |v.z-w.z| ≤ K*|w.e| := by
  obtain ⟨M,r,hM,hr,hm⟩ := h.2
  obtain ⟨K,s,hK,hs,hk⟩ := S.correction
  refine ⟨M+K,min r s,by positivity,lt_min hr hs,?_⟩
  intro w ht he
  obtain ⟨v,hv,ht'⟩ := hm i.pc w.trip (ht.trans (min_le_left _ _))
  have hb : S.back (0,w.e,w.z) = (0,w.e,w.z+S.P 0 w.e) := by simp [Shear.back,S.S0]
  have hc : ∃ v : Trip G i.allows 0 (0,w.e,w.z+S.P 0 w.e), v.labels = w.trip.labels ∧
      |v.time-w.trip.time| ≤ M*w.trip.time^2 := by
    rw [← hb]
    have hc' : ∃ v : Trip G i.allows (S.back 0) (S.back (0,w.e,w.z)), v.labels = w.trip.labels ∧
        |v.time-w.trip.time| ≤ M*w.trip.time^2 := ⟨v,hv,ht'⟩
    rwa [S.back_zero] at hc'
  obtain ⟨v',hv',ht''⟩ := hc
  refine ⟨⟨_,_,v'⟩,hv',ht''.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hK) (sq_nonneg _)),rfl,?_⟩
  change |w.z+S.P 0 w.e-w.z| ≤ _
  rw [add_sub_cancel_left]
  exact (hk _ (he.trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hM.le) (abs_nonneg _))

def OriginalLimits (G F : Pair) (k : ℕ) (i : Kind) (N₀ : ℝ → ℕ) (ν β d E : ℝ) : Prop :=
  ∃ (W : ℝ → Trip (scalar F) i.allows 0 0) (V : ℝ → ReturnWord G i) (M : ℝ), 0 < M ∧
    (∀ᶠ L in 𝓝[>] 0, (V L).trip.labels = (W L).labels ∧ 0 < (V L).trip.len ∧
      ((V L).trip.len:ℝ) ≤ i.m*N₀ L ∧ |(V L).e| ≤ M*L^(2*k+2)) ∧
    Tendsto (fun L => (V L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun L => (W L).amplitude k/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)) ∧
    Tendsto (fun L => β*(W L).energy/L^(2*k+1)) (𝓝[>] 0) (𝓝 E) ∧
    Tendsto (fun L => (V L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k))

end Switching.Two
