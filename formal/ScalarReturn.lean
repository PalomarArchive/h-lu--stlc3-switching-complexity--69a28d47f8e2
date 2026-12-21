module
public import MCSSStatementBase

public import ScalarLift

@[expose] public section

/-! Quantified error of the actual endpoint on the controls of any
closed scalar word, whether or not the target gain is positive. -/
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


theorem Key.copy (h : Key F k β d) (hβ : 0 < β) (i : Kind) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {w : Trip (scalar F) i.allows 0 0}
      {v : ReturnWord F i}, 0 < w.len → w.time ≤ 2*L → RealCopy w v →
      |v.e| ≤ D^2*L*(β*w.energy+w.amplitude k) ∧
      |v.z-(β*w.energy-d*w.amplitude k)| ≤ D*L*(β*w.energy+w.amplitude k) := by
  obtain ⟨D,hD,hh⟩ := h
  refine ⟨D,hD,?_⟩
  filter_upwards [small_uniform hh 1] with L h₀ w v hp ht hw
  have ht' := hw.counts.1
  obtain ⟨b',w',ha,hb⟩ := hw
  obtain ⟨W,hW⟩ := v.trip.peaks
  have hl := half_pos (w.time_pos_iff.mpr hp)
  have h₁ := (h₀ _ hl (by linarith only [ht]) v.trip i.pc (by linarith only [ht']) rfl).2 hb W hW
  obtain ⟨h₂,h₃,h₄⟩ := h₁
  rw [ha.plane_energy,ha.plane_amp]
  have hnn := add_nonneg (mul_nonneg hβ.le (w'.en_nonneg i.pc)) (w'.amp_nonneg i.pc k)
  have hz : b'.2.1 = 0 := ha.last.2.symm
  have he : |v.e-b'.2.1| ≤ D*(w.time/2)*W := h₃.last.2
  rw [hz,sub_zero] at he
  constructor
  · apply he.trans
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ht] : w.time/2 ≤ L)
      hD.le) h₂ hW.nonneg (mul_nonneg hD.le (by linarith only [ht,hl]))
    linarith only [hm]
  · exact h₄.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [ht] : w.time/2 ≤ L) hD.le) hnn)

def Lifted (F : Pair) (k : ℕ) (i : Kind) (N₀ : ℝ → ℕ) (ν β d E : ℝ) : Prop :=
  ∃ (W : ℝ → Trip (scalar F) i.allows 0 0) (V : ℝ → ReturnWord F i) (M : ℝ), 0 < M ∧
    (∀ᶠ L in 𝓝[>] 0, RealCopy (W L) (V L) ∧ 0 < (V L).trip.len ∧
      ((V L).trip.len:ℝ) ≤ i.m*N₀ L ∧ (V L).trip.time ≤ 2*L ∧
      |(V L).e| ≤ M*L^(2*k+2)) ∧
    Tendsto (fun L => (V L).trip.time/(2*L)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun L => (W L).amplitude k/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)) ∧
    Tendsto (fun L => β*(W L).energy/L^(2*k+1)) (𝓝[>] 0) (𝓝 E) ∧
    Tendsto (fun L => (V L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k))

end Switching.Two
