module
public import MCSSStatementBase

public import RelativeKey

@[expose] public section

/-! The scale inequalities of (2.8) with the actual number of
positive-weight legs and the exponent appropriate to every k ≥ 4. -/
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

namespace Descent
variable {w : Trip F C 0 (0,0,z)}

theorem extent (hw : Descent J L w) (hp : w.Peak r) :
    0 < r ∧ r ≤ L ∧ r^(2*k+1) ≤ (2*(k:ℝ)+1)*w.amplitude k ∧
    w.amplitude k ≤ L*r^(2*k) := by
  have h₀ := (abs_nonneg _).trans hp.1.left
  have h₁ : 0 < r := by
    by_contra! h
    have h₂ := (J.negative_tube w hw.pc hw.safe hw.neg.le hw.small hp.1).right
    have hk := J.order
    change |z| ≤ _ at h₂
    rw [le_antisymm h h₀,zero_pow (by omega : 2*k ≠ 0),mul_zero] at h₂
    exact (abs_pos.mpr hw.neg.ne).not_ge h₂
  have h₂ := (w.half_clock J hw.pc hw.safe rfl hw.time).2
  refine ⟨h₁,hp.2 _ h₂,?_,?_⟩
  · obtain ⟨q,hq,he⟩ := w.peak (fun a => |a.1|)
    have hh := hp.2 _ (J.peak_bound w hw.pc hw.safe hq)
    exact (pow_le_pow_left₀ h₁.le hh _).trans (he _ hw.crossing.nodes)
  · rw [← hw.active_const]
    exact w.active_mono hw.pc (cont_high _) continuous_const
      (hp.1.imp fun _ h => pow_le_pow_left₀ (abs_nonneg _) h _)
end Descent

theorem Key.negative (h : Key F k β d) (hβ : 0 < β) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} (w : Trip F C 0 (0,0,z)),
      (∀ {u}, C u → PC u) → z < 0 → w.time = 2*L →
      ∃ b', ∃ w' : Trip (shadow F) C 0 b', Synchronized w w' ∧
        β*w'.energy ≤ (2*d+1)*w.amplitude k := by
  obtain ⟨D,_,hD⟩ := h
  filter_upwards [small_mul D (by norm_num : (0:ℝ) < 1/2),hD] with L h₁ h₂ C z w hc hz ht
  obtain ⟨⟨b',w',hp⟩,h₃⟩ := h₂ w hc ht rfl
  obtain ⟨W,hW⟩ := w.peaks
  have h₄ := (h₃ hp W hW).2.2
  have he : w.amplitude k = w'.amplitude k := hp.horizontal (fun x => |x|^(2*k))
  rw [← he] at h₄
  change |z-(β*w'.energy-d*w.amplitude k)| ≤ _ at h₄
  have hnn := add_nonneg (mul_nonneg hβ.le (w'.en_nonneg hc)) (w.amp_nonneg hc k)
  exact ⟨b',w',hp,by linarith only [hz,(abs_le.mp h₄).1,mul_le_mul_of_nonneg_right h₁.le hnn]⟩

theorem Kind.residual_power (i : Kind) (hk : 4 ≤ k) :
    0 < 2*k-(i.j+2) ∧ 2*k-(i.j+2)+1 = timePower k i ∧
    2*k-(i.j+2)+(i.j+2) = 2*k := by
  unfold timePower j
  rcases i.exp with h|h <;> omega

theorem Kind.peak_cancel (i : Kind) (hk : 4 ≤ k) (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ L)
    (hd : 0 < d) (hq : 0 < N)
    (h : δ*r^(i.j+2)/(N:ℝ)^i.power ≤ (2*d+1)*(L*r^(2*k))) :
    δ/(2*d+1) ≤ (N:ℝ)^i.power*L*r^(2*k-(i.j+2)) ∧
    (N:ℝ)^i.power*L*r^(2*k-(i.j+2)) ≤ ((N:ℝ)*L^(gamma k i))^i.power := by
  obtain ⟨_,h₁,h₂⟩ := i.residual_power hk
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos hr (i.j+2))
    rw [div_le_iff₀ (by positivity)] at h
    have hh : r^(2*k-(i.j+2))*r^(i.j+2) = r^(2*k) := by rw [← pow_add,h₂]
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hh]; ring
  rw [gamma_power k i hL,← h₁,pow_succ,mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' _)
    (by positivity)) hL.le


def ScaleLaw (F : Pair) (k : ℕ) (i : Kind) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} (w : Trip F i.allows 0 (0,0,z)),
    z < 0 → w.time = 2*L → ∀ r, w.Peak r →
    0 < r ∧ r ≤ L ∧ 0 < w.liveCount ∧
    δ ≤ (w.liveCount:ℝ)^i.power*L*r^(2*k-(i.j+2)) ∧
    δ ≤ ((w.liveCount:ℝ)*L^(gamma k i))^i.power

theorem Key.scale (J : Shape F k) (h : Key F k β d)
    (hβ : 0 < β) (hd : 0 < d) (i : Kind) : ScaleLaw F k i := by
  obtain ⟨δ,η,hδ,hη,hc⟩ := J.flat.coarse i hβ
  refine ⟨δ/(2*d+1),by positivity,?_⟩
  filter_upwards [h.negative hβ,J.descent,small_mul 2 hη] with L h₀ h₁ h₂ z w hz ht r hp
  obtain ⟨b',w',hs,he⟩ := h₀ w i.pc hz ht
  have hw := h₁ w i.pc hz ht
  obtain ⟨hr,hr',_,hA⟩ := hw.extent hp
  have ht' : w'.time ≤ η := hs.counts.1.ge.trans (ht.le.trans h₂.le)
  obtain ⟨hq,hq'⟩ := hc w' hs.last.symm ht' _ (hs.peak.mp hp) hr
  rw [← hs.counts.2.2] at hq hq'
  have hh := i.peak_cancel J.order hw.pos hr hr' hd hq
    (hq'.trans (he.trans (mul_le_mul_of_nonneg_left hA (by positivity))))
  exact ⟨hr,hr',hq,hh.1,hh.1.trans hh.2⟩

theorem Affine.scale (i : Kind) : ScaleLaw Affine.model 4 i := by
  obtain ⟨J,_⟩ := Affine.named
  exact Affine.key.scale J (by norm_num) (by norm_num) i

theorem Quadratic.scale (i : Kind) : ScaleLaw Quadratic.model 4 i := by
  obtain ⟨J,_⟩ := Quadratic.named
  exact Quadratic.key.scale J one_pos (by norm_num) i

theorem Family.scale (k : ℕ) (hk : 4 ≤ k) (i : Kind) : ScaleLaw (Family.model k) k i := by
  obtain ⟨J,_⟩ := Family.named k hk
  exact (Family.key k hk).scale J one_pos one_pos i

end Switching.Two
