module

public import AuxSeed.CompareIntegral
public import AuxSeed.SharpLive
public import AuxSeed.SharpCap

@[expose] public section

/-! Consequences for negative-axis words. The synchronized scalar
comparison has the same active count, peak and horizontal moments.
Its energy differs by a quantity of smaller order than L^(2k+1). -/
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

theorem err_gap (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (he : |a.2.1-b.2.1| ≤ H) :
    |errSq a-errSq b| ≤ 2*H := by
  have h := (abs_add_le a.2.1 b.2.1).trans
    (add_le_add (box.mp ha).2.1 (box.mp hb).2.1)
  unfold errSq
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul_of_nonneg_right (h.trans (by norm_num)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

namespace Room
variable (U : Room J)

theorem near_shadow (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)}, Descent J L w →
      ∀ {b'} {w' : Trip (shadow F) C 0 b'},
        Trip.Paired (fun q q' => q.1 = q'.1) w w' →
        Trip.Paired (fun q q' => q.1 = q'.1 ∧
          |q.2.1-q'.2.1| ≤ 2*U.L*J.cap*L^(2*k+2)) w w' ∧
        |w.energy-w'.energy| ≤ ε*L^(2*k+1) := by
  obtain ⟨δ,hδ,h⟩ := short_stays (fun i => (J.comparison.smooth i).continuousAt)
    U.pos
  filter_upwards [small_mul 2 hδ,small_mul (2*U.L) U.pos,
    small_pow (4*U.L*J.cap) he (show 2*k+1 < 2*k+3 by omega)] with L ht hf hs C z w hw b' w' hpair
  have hF : U.Fits 0 (2*L) := by unfold Fits; rw [norm_zero,zero_add]; linarith
  have h₁ := (hF.stays w hw.pc hw.time.le).imp fun q hq => hq.trans U.one
  have h₂ := hw.tube.imp fun q hq => hq.w
  have h₃ := h hw.pc w' (by simpa using hδ.le) (hpair.counts.1.symm.le.trans (hw.time.le.trans ht.le))
  have hsmall : U.L*(0+w.time) < 1 := by rw [zero_add,hw.time]; linarith only [hf,U.one]
  have hp := U.compare_word hw.pc hpair (hF.stays w hw.pc hw.time.le) h₃ h₂ (by simp) le_rfl hsmall
  simp only [zero_add] at hp
  have h₄ : U.L*(J.cap*L^(2*k+1))*w.time = 2*U.L*J.cap*L^(2*k+2) := by
    rw [hw.time,show 2*k+2=2*k+1+1 by omega,pow_succ L (2*k+1)]; ring
  rw [h₄] at hp
  refine ⟨hp,?_⟩
  have h₅ := (hp.enrich h₁ (h₃.imp fun _ hq => hq.trans U.one)).energy_gap hw.pc (fun _ _ hh => err_gap hh.2.1 hh.2.2 hh.1.2)
    (hw.active_const _)
  apply h₅.trans
  rw [show 2*k+3=2*k+2+1 by omega,pow_succ L (2*k+2)] at hs
  linarith only [hs]
end Room

end ProofSeedSwitching.Two
