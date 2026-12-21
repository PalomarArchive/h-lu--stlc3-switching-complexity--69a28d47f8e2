module
public import MCSSStatementBase

public import AttainTune

@[expose] public section

/-! Convert a negative-axis circuit into a ball in physical coordinates,
within strict elapsed time. The three final legs are charged explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


theorem Chart.fill_scaled (H : Chart G F) (U : Room J) (i : Kind) (ht : Tangent H.out)
    (hδ : 0 < δ) (hδ' : δ < 1) (_hB : 0 < B) (hr : 0 < r) :
    ∀ᶠ T in 𝓝[>] 0, ∀ {z : ℝ} {N : ℕ} (w : Trip F i.allows 0 (0,0,z)),
      |z| ≤ B*T^(2*k+1) → r*T^(2*k+1) ≤ (1-δ)*(-z) →
      (1+δ)*(w.time+δ*T) < T → w.len+3 ≤ N →
      euclidean (r*T^(2*k+1)) ⊆ reach G i.allows T N := by
  obtain ⟨c,D,hc,hD,hf⟩ := Closing.original U i ht hδ hδ'
  obtain ⟨ρ,hρ,hclock⟩ := H.physical_short (show 1 < 1+δ by linarith)
  have hk := J.order
  have hp := div_pos hδ hD
  filter_upwards [small_pos,small_lt hρ,small_uniform hf (δ/D),
    small_pow B (pow_pos hp 5) (by omega : 5 < 2*k+1)]
    with T hT hρ' hfill hb z N w hz hx hw hn b hq
  have hpos := mul_pos hr (pow_pos hT (2*k+1))
  have h₀ := pos_of_mul_pos_right (hpos.trans_le hx) (sub_nonneg.mpr hδ'.le)
  obtain ⟨σ,hσ,hσ'⟩ := Closing.root5 h₀
  have h₁ : σ ≤ δ/D*T := by
    apply (pow_le_pow_iff_left₀ hσ.le (by positivity) (by decide : 5 ≠ 0)).mp
    rw [hσ',mul_pow]
    exact (neg_le_abs z).trans (hz.trans hb)
  have h₂ : b ∈ euclidean ((1-δ)*σ^5) := by
    rw [hσ']
    exact lt_of_lt_of_le hq (pow_le_pow_left₀ hpos.le hx 2)
  obtain ⟨v,hv,hv'⟩ := hfill _ hσ h₁ (0,0,z) b rfl (by simp; positivity)
    (by simp [hσ']) h₂
  have h₃ : v.time ≤ δ*T := hv'.trans ((mul_le_mul_of_nonneg_left h₁ hD.le).trans (by
    rw [← mul_assoc,mul_div_cancel₀ _ hD.ne']))
  have h₄ : (1+δ)*(w.append v).time < T := by
    rw [Trip.append_time]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right h₃ _) (by positivity)).trans_lt hw
  have h₅ : (w.append v).time ≤ ρ :=
    (le_mul_of_one_le_left (w.append v).nonneg (by linarith : 1 ≤ 1+δ)).trans
      (h₄.le.trans hρ'.le)
  obtain ⟨w',hw',ht'⟩ := hclock i.pc (w.append v) h₅
  rw [Trip.append_len,hv] at hw'
  exact ⟨w',by omega,by omega,ht'.trans_lt h₄⟩

theorem Chart.budget_lower (H : Chart G F) (A : Jet J) (i : Kind) (ht : Tangent H.out)
    (hx : A.threshold i < x) (hxy : x < y)
    (hr : 0 < r) (hr' : r < radiusProfile A.depth (A.threshold i) i.power x) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^(gamma k i) →
      euclidean (r*T^(2*k+1)) ⊆ reach G i.allows T N := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨s,δ,hs,hδ,hδ',ht₀,hn₀,hz₀⟩ := A.recovery_tune i hx hxy hr'
  have hD := J.density_pos i ((A.threshold_pos i).trans hx)
  obtain ⟨B,hB,hc⟩ := A.circuit i hD hδ
  have hf := H.fill_scaled U i ht hδ hδ' (mul_pos hB (pow_pos hs (2*k+1))) hr
  filter_upwards [small_pos,hf,small_uniform hc s,
    small_uniform ((small_gamma J.order i).eventually (gt_mem_nhds hδ)) s]
    with T hT hfill hcir hγ N hn
  have hsT := mul_pos hs hT
  obtain ⟨z,w,hw,hl,hz,hz'⟩ := hcir _ hsT le_rfl
  apply hfill w
  · rw [mul_assoc,← mul_pow]; exact hz
  · rw [mul_pow] at hz'
    linarith only [mul_lt_mul_of_pos_right hz₀ (pow_pos hT (2*k+1)),
      mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hδ'.le)]
  · linarith only [mul_lt_mul_of_pos_right ht₀ hT,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 1+δ by positivity)]
  · have ht₁ := hγ _ hsT le_rfl
    have hs₁ := mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos hs (gamma k i)).le
    have hlen : ((w.len:ℝ)+3) ≤ (N:ℝ) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hsT (gamma k i))
      rw [Real.mul_rpow hs.le hT.le] at ht₁ hl ⊢
      linarith only [ht₁,hs₁,hn₀,hl]
    exact_mod_cast hlen

end Switching.Two
