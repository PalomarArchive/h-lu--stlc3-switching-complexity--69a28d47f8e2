module
public import MCSSStatementBase

public import RelativeHeight

@[expose] public section

/-! Comparison and price of replacing actual transverse energy by
that of the scalar word, with a common bound based on the true peak. -/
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

namespace Room
variable (U : Room J)

theorem energy_replace :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b b' : State}
      {w : Trip F C 0 b} {w' : Trip (shadow F) C 0 b'},
      (∀ {u}, C u → PC u) → w.time = 2*L → b.1 = 0 → Synchronized w w' →
      ∀ W : ℝ, Peaks w W →
      Trip.Paired (fun q q' => q.1 = q'.1 ∧ |q.2.1-q'.2.1| ≤ 4*U.L*L*W) w w' ∧
      |w.energy-w'.energy| ≤ 4*U.L*L*W := by
  obtain ⟨δ,hδ,h⟩ := short_stays (fun i => (J.comparison.smooth i).continuousAt) U.pos
  filter_upwards [small_pos,small_lt one_pos,small_mul 2 hδ,small_mul (2*U.L) U.pos]
    with L hL hl ht hf C b b' w w' hc hw hx hpair W hW
  have hF : U.Fits 0 (2*L) := by unfold Fits; rw [norm_zero]; linarith
  have hs := hF.stays w hc hw.le
  have hs' := h hc w' (by simpa using hδ.le) (hpair.counts.1.symm.le.trans (hw.le.trans ht.le))
  have hsmall : U.L*(0+w.time) < 1 := by rw [zero_add,hw]; linarith only [hf,U.one]
  have hp := U.compare_word hc hpair hs hs' hW.1 (by simp) le_rfl hsmall
  rw [zero_add,hw] at hp
  have hu := U.Lpos
  have hnn := hW.nonneg
  refine ⟨hp.imp (fun _ _ hq => ⟨hq.1,by linarith only [hq.2,mul_nonneg (mul_pos hu hL).le hnn]⟩),?_⟩
  have h₁ := hp.enrich (hs.imp fun _ hq => hq.trans U.one) (hs'.imp fun _ hq => hq.trans U.one)
  have h₂ (H : ℝ) : w.active (fun _ => H) = L*H := by
    rw [w.active_const J hc (hF.local_data w hc hw.le),hw,hx,Prod.fst_zero]
    ring
  have h₃ := h₁.energy_gap hc (fun _ _ hh => err_gap hh.2.1 hh.2.2 hh.1.2) (h₂ _)
  apply h₃.trans
  linarith only [mul_le_mul_of_nonneg_right hl.le (mul_nonneg (mul_pos hu hL).le hnn)]
end Room

variable {K Y : ℝ}

theorem price_replace (hβ : 0 < β) (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) (hl : L ≤ 1)
    (hs : M*K*L ≤ 1/2) (hW : 0 ≤ W) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (h₁ : W ≤ M*(Y+B)) (h₂ : |z-(β*Y-d*B)| ≤ M*L*(Y+B)) (h₃ : |Y-E| ≤ K*L*W) :
    W ≤ 2*M*(1+1/β)*(β*E+B) ∧
    |z-(β*E-d*B)| ≤ (M*(1+1/β)+(M+β)*K*(2*M*(1+1/β)))*L*(β*E+B) := by
  have hb : E+B ≤ (1+1/β)*(β*E+B) := by
    have hh : 1/β*(β*E) = E := by field_simp
    linarith only [hh,mul_nonneg hβ.le hE,div_nonneg hB hβ.le,
      mul_nonneg (div_pos one_pos hβ).le hB]
  have ha : Y+B ≤ (1+1/β)*(β*E+B) + K*L*W := by linarith only [hb,(abs_le.mp h₃).2]
  have hw : W ≤ 2*M*(1+1/β)*(β*E+B) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left ha hM.le,mul_le_mul_of_nonneg_right hs hW]
  refine ⟨hw,?_⟩
  have hz := abs_sub_le z (β*Y-d*B) (β*E-d*B)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hβ] at hz
  have hn := mul_nonneg (mul_pos (mul_pos hM hK) hL).le hW
  linarith only [hz,h₂,mul_le_mul_of_nonneg_left h₃ hβ.le,
    mul_le_mul_of_nonneg_left ha (mul_pos hM hL).le,mul_le_mul_of_nonneg_right hl hn,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ (M+β)*K*L by positivity)]

end Switching.Two
