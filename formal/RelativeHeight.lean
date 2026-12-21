module
public import MCSSStatementBase

public import RelativePoint

@[expose] public section

/-! Bounds in terms of the true maximum and the actual transverse
energy. For short words the constants are uniform in the number of legs. -/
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


variable {f : State → ℝ} {φ χ : ℝ → State → ℝ}
theorem Along.absolute_bound (hf : Along F f φ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (χ u)) (hb : w.On (fun q => ∀ u, C u → |φ u q| ≤ χ u q)) :
    w.On (fun q => |f q-f a| ≤ w.total χ) := by
  have hl := hf.split (along_const 0) w hc (hb.imp fun _ h u hu =>
    ⟨(abs_le.mp (h u hu)).2,neg_nonpos.mpr ((abs_nonneg _).trans (h u hu))⟩)
  have hr := hf.negate.split (along_const 0) w hc (hb.imp fun _ h u hu =>
    ⟨neg_le.mp (abs_le.mp (h u hu)).1,neg_nonpos.mpr ((abs_nonneg _).trans (h u hu))⟩)
  exact (hl.and hr).imp fun _ h => abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩

def Peaks (w : Trip F C a b) (W : ℝ) : Prop :=
  w.On (fun q => |q.2.2| ≤ W) ∧ ∀ B : ℝ, w.On (fun q => |q.2.2| ≤ B) → W ≤ B

theorem Trip.peaks (w : Trip F C a b) : ∃ W, Peaks w W :=
  w.max (show Continuous (fun q : State => |q.2.2|) by fun_prop)

theorem Peaks.nonneg {w : Trip F C a b} (hW : Peaks w W) : 0 ≤ W :=
  (abs_nonneg _).trans hW.1.left

namespace Room
variable (U : Room J)

include U in
theorem preliminary (hβ : 0 < β) (hd : 0 < d) (h : Relative F k β d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b : State}
      (w : Trip F C 0 b), (∀ {u}, C u → PC u) → w.time = 2*L → b.1 = 0 →
      ∀ W : ℝ, Peaks w W →
      W ≤ M*(w.energy+w.amplitude k+L*W) ∧
      |b.2.2-(β*w.energy-d*w.amplitude k)| ≤ M*L*(w.energy+w.amplitude k+W) := by
  obtain ⟨K,hK,hK'⟩ := U.pointwise hβ hd h
  have hu := U.Lpos
  have hb := U.bill_pos
  refine ⟨2*K*U.bill+2*U.L,by positivity,?_⟩
  filter_upwards [small_pos,small_lt one_pos,small_mul (2*U.L) U.pos,
    small_mul U.L (by norm_num : (0:ℝ) < 1/16),hK'] with L hL hl hs h₀ he C b w hc ht hx W hW
  have hF : U.Fits 0 (2*L) := by unfold Fits; rw [norm_zero]; linarith
  have hs₁ := hF.stays w hc ht.le
  have hs₂ := (w.half_clock J hc (hF.local_data w hc ht.le) hx ht).2
  have h₁ := U.raw_total w hc hs₁ hx
    (hs₂.imp fun _ hq => (mul_le_mul_of_nonneg_left hq hu.le).trans h₀.le) hW.1
  rw [ht] at h₁
  have h₂ := he w hc ht W hW.1
  have h₃ := along_w.absolute_bound w (χ := fun u q => K*rawCost k u q+U.L*W)
    (fun u => (continuous_const.mul (raw_cont k u)).add continuous_const)
    (h₂.imp fun _ hp u hv => (hp u hv).2)
  have h₄ := hW.2 _ (h₃.imp fun _ hp => by simpa using hp)
  have h₅ := along_w.error w (χ := fun u q => K*L*rawCost k u q+U.L*W)
    (ψ := predicted k β d)
    (fun u => (continuous_const.mul (raw_cont k u)).add continuous_const)
    (predicted_cont k β d) (h₂.imp fun _ hp u hv => (hp u hv).1)
  rw [w.total_add (φ := fun u q => K*rawCost k u q) (ψ := fun _ _ => U.L*W)
      (fun u => continuous_const.mul (raw_cont k u)) (fun _ => continuous_const),
    w.total_mul,w.total_const,ht] at h₄
  rw [w.total_add (φ := fun u q => K*L*rawCost k u q) (ψ := fun _ _ => U.L*W)
      (fun u => continuous_const.mul (raw_cont k u)) (fun _ => continuous_const),
    w.total_mul,w.total_const,w.predicted_total,ht,Prod.snd_zero,Prod.snd_zero,sub_zero] at h₅
  have hS := add_nonneg (w.en_nonneg hc) (w.amp_nonneg hc k)
  have h₆ := mul_nonneg (mul_pos hK hb).le hS
  have h₇ := mul_nonneg hu.le hS
  constructor
  · linarith only [h₄,mul_le_mul_of_nonneg_left h₁ hK.le,h₆,h₇]
  have h₈ := mul_le_mul_of_nonneg_left hl.le
    (mul_nonneg (mul_pos (mul_pos hK hb) hL).le hW.nonneg)
  linarith only [h₅,mul_le_mul_of_nonneg_left h₁ (mul_pos hK hL).le,h₈,
    mul_nonneg hL.le h₆,mul_nonneg hL.le h₇]
end Room


theorem Relative.actual (J : Shape F k) (h : Relative F k β d) (hβ : 0 < β) (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b : State}
      (w : Trip F C 0 b), (∀ {u}, C u → PC u) → w.time = 2*L → b.1 = 0 →
      ∀ W : ℝ, Peaks w W →
      W ≤ M*(w.energy+w.amplitude k) ∧
      |b.2.2-(β*w.energy-d*w.amplitude k)| ≤ M*L*(w.energy+w.amplitude k) := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨K,hK,hK'⟩ := U.preliminary hβ hd h
  refine ⟨K*(3+2*K),by positivity,?_⟩
  filter_upwards [small_pos,small_mul K (by norm_num : (0:ℝ) < 1/2),hK']
    with L hL hl h₀ C b w hc ht hx W hW
  obtain ⟨h₁,h₂⟩ := h₀ w hc ht hx W hW
  have h₃ : W ≤ 2*K*(w.energy+w.amplitude k) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hl.le hW.nonneg]
  have h₄ := add_nonneg (w.en_nonneg hc) (w.amp_nonneg hc k)
  refine ⟨h₃.trans (mul_le_mul_of_nonneg_right ?_ h₄),h₂.trans ?_⟩
  · nlinarith only [hK,sq_nonneg K]
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hK hL).le,
    mul_nonneg (mul_pos hK hL).le h₄]

end Switching.Two
