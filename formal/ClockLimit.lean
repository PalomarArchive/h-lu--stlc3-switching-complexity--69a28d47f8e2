module
public import MCSSStatementBase

public import ClockReturn

@[expose] public section

/-! Original-coordinate endpoints for every prescribed integral price.
No compactification of the alphabet or of the set of words is used. -/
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

variable {S : Shear} {f g : ℝ → ℝ}

theorem transfer_limit (h : Tendsto f (𝓝[>] 0) (𝓝 x))
    (he : ∀ᶠ L in 𝓝[>] 0, |g L-f L| ≤ M*L) :
    Tendsto g (𝓝[>] 0) (𝓝 x) := by
  have hm : Tendsto (fun L : ℝ => M*L) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      ((continuous_const.mul continuous_id').tendsto 0) :
      Tendsto (fun L => M*L) (𝓝[>] 0) (𝓝 (M*0)))
  have h₀ : Tendsto (fun L => g L-f L) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he hm
  simpa only [sub_add_cancel,zero_add] using h₀.add h

def ReturnTransfer (F G : Pair) (i : Kind) : Prop :=
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ w : ReturnWord F i, w.trip.time ≤ δ → |w.e| ≤ δ →
      ∃ v : ReturnWord G i, v.trip.labels = w.trip.labels ∧
        |v.trip.time - w.trip.time| ≤ K*w.trip.time^2 ∧ v.e = w.e ∧ |v.z-w.z| ≤ K*|w.e|

theorem ReturnTransfer.transfer_limits (hc : ReturnTransfer F G i)
    (V : ℝ → ReturnWord F i)
    (hv : ∀ᶠ L in 𝓝[>] 0, (V L).trip.time ≤ 4*L ∧ |(V L).e| ≤ M*L^(2*k+2))
    (ht : Tendsto (fun L => (V L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1))
    (hz : Tendsto (fun L => (V L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 z)) :
    ∃ (U : ℝ → ReturnWord G i) (K : ℝ), 0 < K ∧
      (∀ᶠ L in 𝓝[>] 0, (U L).trip.labels = (V L).trip.labels ∧
        |(U L).trip.time-(V L).trip.time| ≤ K*(V L).trip.time^2 ∧
        (U L).e = (V L).e ∧ |(U L).z-(V L).z| ≤ K*|(V L).e|) ∧
      Tendsto (fun L => (U L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun L => (U L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨K,δ,hK,hδ,hk⟩ := hc
  have chooseU (L : ℝ) : ∃ U : ReturnWord G i,
      (V L).trip.time ≤ δ → |(V L).e| ≤ δ →
      U.trip.labels = (V L).trip.labels ∧
      |U.trip.time-(V L).trip.time| ≤ K*(V L).trip.time^2 ∧
      U.e = (V L).e ∧ |U.z-(V L).z| ≤ K*|(V L).e| := by
    by_cases h : (V L).trip.time ≤ δ ∧ |(V L).e| ≤ δ
    · obtain ⟨U,hU⟩ := hk _ h.1 h.2
      exact ⟨U,fun _ _ => hU⟩
    exact ⟨⟨0,0,.nil 0⟩,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose U hU using chooseU
  have hp : ∀ᶠ L in 𝓝[>] 0, (U L).trip.labels = (V L).trip.labels ∧
      |(U L).trip.time-(V L).trip.time| ≤ K*(V L).trip.time^2 ∧
      (U L).e = (V L).e ∧ |(U L).z-(V L).z| ≤ K*|(V L).e| := by
    filter_upwards [hv,small_mul 4 hδ,small_power M hδ (by omega : 0 < 2*k+2)]
      with L h₀ h₁ h₂
    exact hU L (h₀.1.trans h₁.le) (h₀.2.trans h₂)
  refine ⟨U,K,hK,hp,?_,?_⟩
  · apply transfer_limit (M := 8*K) ht
    filter_upwards [small_pos,hp,hv] with L hL h₁ h₂
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)]
    apply h₁.2.1.trans
    have h₃ := pow_le_pow_left₀ (V L).trip.nonneg h₂.1 2
    linarith only [mul_le_mul_of_nonneg_left h₃ hK.le]
  apply transfer_limit (M := K*M) hz
  filter_upwards [small_pos,hp,hv] with L hL h₁ h₂
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hL _),div_le_iff₀ (by positivity)]
  apply h₁.2.2.2.trans
  have h₃ := h₂.2
  rw [show 2*k+2=2*k+1+1 by omega,pow_succ L (2*k+1)] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ hK.le]

theorem Lifted.transfer (h : Lifted F k i N₀ ν β d E) (hc : ReturnTransfer F G i) :
    OriginalLimits G F k i N₀ ν β d E := by
  obtain ⟨W,V,M,hM,hv,ht,ha,he,hz⟩ := h
  have hs : ∀ᶠ L in 𝓝[>] 0, (V L).trip.time ≤ 4*L ∧ |(V L).e| ≤ M*L^(2*k+2) := by
    filter_upwards [hv,small_pos] with L h₀ hL
    exact ⟨by linarith only [h₀.2.2.2.1,hL],h₀.2.2.2.2⟩
  obtain ⟨U,_,_,hp,ht',hz'⟩ := hc.transfer_limits V hs ht hz
  refine ⟨W,U,M,hM,?_,ht',ha,he,hz'⟩
  filter_upwards [hp,hv] with L h₁ h₂
  have h₃ : (U L).trip.len = (V L).trip.len := by
    rw [← Trip.labels_length,← Trip.labels_length,h₁.1]
  rw [h₃]
  exact ⟨h₁.1.trans h₂.1.labels.symm,h₂.2.1,h₂.2.2.1,by rw [h₁.2.2.1]; exact h₂.2.2.2.2⟩

theorem Lifted.original (h : Lifted F k i N₀ ν β d E) (hc : Clocks G F S) :
    OriginalLimits G F k i N₀ ν β d E :=
  h.transfer (hc.returning i)

theorem Jet.attain_original (A : Jet J) (h : Relative F k A.β A.d) (hc : Clocks G F S)
    (i : Kind) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N₀ L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    (hf : Density f) :
    OriginalLimits G F k i N₀ J.ν A.β A.d (A.K i/μ^i.power * expense J.ν i f) :=
  (A.attain_lift h i hμ hN hf).original hc

end Switching.Two
