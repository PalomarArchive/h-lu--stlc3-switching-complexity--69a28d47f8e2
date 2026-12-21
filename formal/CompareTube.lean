module
public import MCSSStatementBase

public import CompareLeg

@[expose] public section

/-! Uniform comparison through an arbitrary number of consecutive
positive-duration legs. The bound depends on the total duration. -/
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

theorem compare_word {w : Trip F C a b} {w' : Trip (shadow F) C a' b'}
    (hc : ∀ {u}, C u → PC u) (hp : Trip.Paired (fun q q' => q.1 = q'.1) w w')
    (hs : w.On (fun q => ‖q‖ ≤ U.d)) (hs' : w'.On (fun q => ‖q‖ ≤ U.d))
    (hw : w.On (fun q => |q.2.2| ≤ H)) (he : |a.2.1-a'.2.1| ≤ U.L*H*l)
    (hl : 0 ≤ l) (hT : U.L*(l+w.time) < 1) :
    Trip.Paired (fun q q' => q.1 = q'.1 ∧ |q.2.1-q'.2.1| ≤ U.L*H*(l+w.time)) w w' := by
  induction hp generalizing l with
  | nil hx => exact .nil ⟨hx,by simpa [Trip.time] using he⟩
  | @cons a b c a' b' c' u hu p p' w w' ht hx _ ih =>
    rw [Trip.On] at hs hs' hw
    rw [Trip.time,← add_assoc] at hT ⊢
    have hH : 0 ≤ H := (abs_nonneg _).trans hw.1.left
    have hL := U.Lpos
    have hh : U.L*(l+p.h) < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.nonneg) hL.le) hT
    have h := U.compare_leg (hc hu) ht hx hs.1 hs'.1 hw.1 he hl hh
    have hb := h _ ⟨p.pos.le,le_rfl⟩
    rw [p.finish,ht,p'.finish,← ht] at hb
    refine .cons ht (fun t hₜ => ⟨hx _ hₜ,(h _ hₜ).trans ?_⟩)
      (ih hs.2 hs'.2 hw.2 hb (add_nonneg hl p.pos.le) hT)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.nonneg) (by positivity)

theorem comparison :
    ∀ᶠ T in 𝓝[>] 0, ∀ {C : Alphabet} (_hc : ∀ {u}, C u → PC u)
      {b : State} (w : Trip F C 0 b), w.time ≤ T → ∀ H : ℝ,
      w.On (fun q => |q.2.2| ≤ H) → ∃ b', ∃ w' : Trip (shadow F) C 0 b',
      Trip.Paired (fun q q' => q.1 = q'.1 ∧ |q.2.1-q'.2.1| ≤ U.L*H*w.time) w w' := by
  obtain ⟨V⟩ := room_exists J.comparison
  obtain ⟨δ,hδ,h⟩ := short_stays (fun i => (J.comparison.smooth i).continuousAt) U.pos
  filter_upwards [small_mul U.L U.pos,small_mul V.L V.pos,small_lt hδ]
    with T hu hv ht C hc b w hw H hH
  have hF : U.Fits 0 T := by simpa [Fits] using hu
  have hG : V.Fits 0 T := by simpa [Fits] using hv
  have hs := hF.stays w hc hw
  obtain ⟨b',w',hp⟩ := w.match_word hc (hF.local_data w hc hw) (by rfl) (hG.mono hw)
  have hs' := h hc w' (by simpa using hδ.le) (hp.counts.1.symm.le.trans (hw.trans ht.le))
  have h₁ : U.L*(0+w.time) < 1 := by
    rw [zero_add]
    exact (mul_le_mul_of_nonneg_left hw U.Lpos.le).trans_lt (hu.trans_le U.one)
  refine ⟨b',w',?_⟩
  simpa using U.compare_word hc hp hs hs' hH (by simp) le_rfl h₁

end Room

end Switching.Two
