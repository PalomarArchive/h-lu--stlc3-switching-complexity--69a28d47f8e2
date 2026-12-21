module

public import AuxSeed.CompareLast

@[expose] public section

/-! Uniform local bound and height formula with the energy of the
scalar comparison on the same controls and times. -/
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

abbrev Synchronized (w : Trip F C 0 b) (w' : Trip (shadow F) C 0 b') :=
  Trip.Paired (fun q q' => q.1 = q'.1) w w'

variable (J) in
include J in
theorem Shape.scalar_exists :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b : State} (w : Trip F C 0 b),
      (∀ {u}, C u → PC u) → w.time = 2*L →
      ∃ b', ∃ w' : Trip (shadow F) C 0 b', Synchronized w w' := by
  obtain ⟨V⟩ := room_exists J.comparison
  obtain ⟨δ,hδ,_,_,h⟩ := J.safe
  filter_upwards [small_mul (2*V.L) V.pos,small_mul 2 hδ] with L hv ht C b w hc hw
  have hs := h hc w (by simpa using hδ.le) (hw.le.trans ht.le)
  have hf : V.Fits 0 w.time := by unfold Room.Fits; rw [norm_zero,hw]; linarith
  exact w.match_word hc hs rfl hf

namespace Jet
variable (A : Jet J)

theorem scalar_error (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)}, Descent J L w →
      ∀ {b'} {w' : Trip (shadow F) C 0 b'}, Synchronized w w' →
      |A.β*w.normE k L-A.β*w'.normE k L| ≤ ε := by
  obtain ⟨U⟩ := room_exists J
  have hβ := A.βpos
  filter_upwards [U.near_shadow (div_pos he hβ)] with L h C z w hw b' w' hp
  have h₁ := (h hw hp).2
  have hL := hw.pos
  have h₂ : |w.normE k L-w'.normE k L| ≤ ε/A.β := by
    rw [Trip.normE,Trip.normE,← sub_div,abs_div,abs_of_pos (pow_pos hL _),
      div_le_iff₀ (by positivity)]
    exact h₁
  rw [← mul_sub,abs_mul,abs_of_pos hβ,mul_comm]
  exact (le_div_iff₀ hβ).mp h₂

theorem scalar_height (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)}, Descent J L w →
      ∀ {b'} {w' : Trip (shadow F) C 0 b'}, Synchronized w w' →
      |(-z)/L^(2*k+1)-(A.d*w.normB k L-A.β*w'.normE k L)| ≤ ε := by
  have hh := half_pos he
  filter_upwards [A.height hh,A.scalar_error hh] with L h₁ h₂ C z w hw b' w' hp
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h₁ hw)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (h₂ hw hp)
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₄,h₅,h₆]

theorem scalar_cost (i : Kind) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} (w : Trip F i.allows 0 (0,0,z)),
      z < 0 → w.time = 2*L → (w.len:ℝ)*L^(gamma k i) ≤ M →
      ∀ {b'} {w' : Trip (shadow F) i.allows 0 b'}, Synchronized w w' →
      A.K i*(w.normA i L)^i.j ≤ w'.scaledCost i A.β L+ε ∧
      w'.scaledCost i A.β L ≤ M^i.power*(A.β*J.cap)+ε := by
  have hh := half_pos he
  have hm := pow_pos hM i.power
  filter_upwards [J.descent,A.local_count i M hh,A.scalar_error (div_pos hh hm)]
    with L hd h₁ h₂ z w hz ht hb b' w' hp
  have hw := hd w i.pc hz ht
  obtain ⟨h₃,h₄⟩ := h₁ w hz ht hb
  have h₅ : |w.scaledCost i A.β L-w'.scaledCost i A.β L| ≤ ε/2 := by
    have hL := hw.pos
    rw [w.cost_eq i A.β J.order hL,w'.cost_eq i A.β J.order hL,← hp.counts.2.2,← mul_sub,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w.liveCount:ℝ)^i.power*L^(timePower k i))]
    exact (mul_le_mul (w.charged i k hL hb) (h₂ hw hp) (abs_nonneg _) hm.le).trans
      (mul_div_cancel₀ _ hm.ne').le
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₅
  constructor <;> linarith only [h₃,h₄,h₆,h₇,he]
end Jet

end ProofSeedSwitching.Two
