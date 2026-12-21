module
public import MCSSStatementBase

public import OriginOpen

@[expose] public section

/-! Return to physical coordinates. We choose a ball whose center has
height σ⁵/2 and whose radius is at most σ⁵/4. No point in it is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper.Blowup
open Set Filter Metric Affine.Flow Variation
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {p : State} {s a r κ : ℝ} {R : ℝ → Pair}

def offset (s : ℝ) : State := (0,0,(1/2)*s^5)

theorem offset_target (h : Affine.Flow.Tangent φ) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ p : State, p - offset s ∈ euclidean (b*s^5) →
        let q := target s (φ p)
        ‖p‖ ≤ s^5 ∧ |q.1| ≤ δ ∧ |q.2.1| ≤ δ ∧ |q.2.2-1/2| ≤ δ := by
  obtain ⟨K,_,hh⟩ := target_estimate h
  let b := min (δ/2) (1/4)
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ δ/2 := min_le_left _ _
  have hb₂ : b ≤ 1/4 := min_le_right _ _
  refine ⟨b,hb,by linarith,?_⟩
  filter_upwards [hh,small_pos,small_power 2 hd (by decide : 0 < 4),
    small_power 2 hd (by decide : 0 < 3),small_power K (half_pos hd) (by decide : 0 < 5)]
    with s hh hs h₁ h₂ h₃ p hp
  have h₀ := pow_pos hs 5
  have hp' := euclidean_box (mul_pos hb h₀) hp
  have he : ‖offset s‖ ≤ (1/2)*s^5 := by
    exact box.mpr ⟨by simpa [offset] using (show 0 ≤ (1/2)*s^5 by positivity),
      by simpa [offset] using (show 0 ≤ (1/2)*s^5 by positivity),
      (abs_of_pos (by positivity : 0 < (1/2)*s^5)).le⟩
  have hu : ‖p‖ ≤ s^5 := by
    have hw := norm_add_le (p-offset s) (offset s)
    rw [sub_add_cancel] at hw
    linarith only [hw,hp',he,mul_le_mul_of_nonneg_right hb₂ h₀.le,h₀]
  obtain ⟨hx,hy,hz⟩ := hh p hu
  have hw : |p.2.2/s^5-1/2| ≤ b := by
    rw [div_sub' h₀.ne',mul_comm (s^5),abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    exact (box.mp hp').2.2
  exact ⟨hu,hx.trans h₁,hy.trans h₂,abs_le.mpr
    ⟨by linarith only [(abs_le.mp hz).1,(abs_le.mp hw).1,h₃,hb₁],
     by linarith only [(abs_le.mp hz).2,(abs_le.mp hw).2,h₃,hb₁]⟩⟩

theorem origin_back {q : State} (hs : 0 < s) (hp : Inside 0 r p)
    (T : Origin (rescaled M κ c β s) p q) :
    ∃ w : Trip M End 0 (dilation (s,q)), w.labels = [1,-1,1] ∧ w.time ≤ 3*r*s := by
  obtain ⟨x,y,l,m,n,h₁,h₂,h₃⟩ := T
  rw [show (0:State) = dilation (s,0) by ext <;> simp [dilation]]
  refine ⟨.cons (.inr rfl) (dilate_leg hs l) (.cons (.inl rfl) (dilate_leg hs m)
    (.cons (.inr rfl) (dilate_leg hs n) (.nil _))),rfl,?_⟩
  simp only [Trip.time,dilate_leg,h₁,h₂,h₃,add_zero]
  rw [← mul_add,← mul_add,mul_comm (3*r)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp.1.2,hp.2.1.2,hp.2.2.2]) hs.le

theorem offset_scale (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ b A : ℝ, 0 < b ∧ b < 1/2 ∧ 0 < A ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ p : State, p - offset s ∈ euclidean (b*s^5) →
        ∃ w : Trip F End 0 p, w.labels = [1,-1,1] ∧ w.time ≤ A*s := by
  obtain ⟨δ,r,hd,hr,h⟩ := origin_box N D
  obtain ⟨b,hb,hb',ht⟩ := offset_target N.out hd
  obtain ⟨a,ha,hh⟩ := back_short N
  obtain ⟨c',hc,hc'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp N.left
  refine ⟨b,6*r,hb,hb',by positivity,?_⟩
  filter_upwards [ht,small_pos,small_lt hd,small_mul (3*r) ha,
    small_power 1 hc (by decide : 0 < 5)] with s ht hs hδ ha' hc'' p hp
  obtain ⟨hu,hx,hy,hz⟩ := ht p hp
  obtain ⟨q,hq,hq'⟩ := h s (by rw [abs_of_pos hs]; exact hδ.le) (target s (φ p)) hx hy hz
  have hw := origin_back hs hq hq'
  rw [target_eq hs] at hw
  obtain ⟨w,hl,hw⟩ := hw
  have hv := hh w (by simpa using ha.le) (hw.trans ha'.le)
  rw [one_mul] at hc''
  have hi : ξ (φ p) = p := hc' (mem_closedBall_zero_iff.mpr (hu.trans hc''))
  rw [N.back.zero,hi] at hv
  obtain ⟨v,hl',hv⟩ := hv
  exact ⟨v,hl'.trans hl,by linarith only [hw,hv]⟩

end Switching.Two.Paper.Blowup
