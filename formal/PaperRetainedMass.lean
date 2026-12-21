module
public import MCSSStatementBase

public import PaperMiddlePrice

@[expose] public section

/-! Uniform error of replacing the active moment on each kept piece
by its midpoint value. The estimate is uniform even when alpha < 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection


theorem Setup.kept_mass (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D δ ζ : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u a b} {v : Leg G u a b},
      Short J₀ D r L v → 0 < wt u → Kept i g ψ ν δ ζ L v →
      wt u*v.integral (lowMoment i L) ≤ mass i L v + ε*length v := by
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const i.αpos.le).continuousOn) ε he
  have hv := D₀.signs.2.1
  filter_upwards [small_pos,P₀.fast D hv.1 (half_pos hη)] with L hL hl u a b v V hp hx
  have W := P₀.arc V hp
  have hb := hx.2.speed hv.2
  have hb' : |activeSlope u| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hb,hv.1],(active_slope V.input hp).2⟩
  have ht : length v/2 ∈ Icc 0 (length v) :=
    ⟨(half_pos W.active.pos).le,(half_lt_self W.active.pos).le⟩
  have hm : |middle v|/L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hL.le,(div_le_one hL).mpr (W.x _ ht)⟩
  have h₁ : v.On (fun p => lowMoment i L p ≤ (|middle v|/L)^i.α+ε) := by
    intro t ht'
    have hi : wt u*t ∈ Icc 0 (length v) :=
      ⟨mul_nonneg hp.le ht'.1,mul_le_mul_of_nonneg_left ht'.2 hp.le⟩
    have h₀ : |(v.g t).1|/L ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (abs_nonneg _) hL.le,(div_le_one hL).mpr (V.x _ ht')⟩
    have h₂ := (W.diam hb' ht hi).trans (hl V hp hb)
    have h₃ : |(v.g t).1-middle v| ≤ η/2*L := by
      simpa only [legX,mul_div_cancel_left₀ _ hp.ne',middle] using h₂
    have h₄ := h _ h₀ _ hm (by
      rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hL]
      exact ((div_le_iff₀ hL).mpr ((abs_abs_sub_abs_le _ _).trans h₃)).trans_lt (half_lt_self hη))
    rw [Real.dist_eq] at h₄
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h₄.le)
  have h₅ := mul_le_mul_of_nonneg_left (v.integral_le (cont_low i L) h₁) hp.le
  exact h₅.trans_eq (by unfold mass length; ring)

theorem hidden (J : Shape G k) (i : Kind) (hL : 0 < L)
    (V : Short J D r L v₀) (hr : r ≤ J.r) (hp : 0 < wt u)
    (hx : ¬ Exposed (legX v₀) δ L (length v₀)) :
    wt u*v₀.integral (lowMoment i L) ≤ (2*δ)^i.α*length v₀ := by
  have h₁ : v₀.rad ≤ 2*δ*L := by
    simpa only [legX,length,zero_div,mul_div_cancel_left₀ _ hp.ne',v₀.start,v₀.finish,
      Leg.rad] using (lt_of_not_ge hx).le
  have h₂ : v₀.On (fun p => lowMoment i L p ≤ (2*δ)^i.α) := by
    intro t ht
    have h₃ := J.ray_between V.input (V.tube.imp fun _ h => h.trans hr) ht
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hL).mpr (h₃.trans h₁)) i.αpos.le
  exact (mul_le_mul_of_nonneg_left (v₀.integral_le (cont_low i L) h₂) hp.le).trans_eq
    (by unfold length; ring)

open scoped Classical

theorem Setup.account (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D ζ : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u a b} {v : Leg G u a b},
      Short J₀ D r L v → i.allows u →
      wt u*v.integral (lowMoment i L) ≤ retained i g ψ ν δ ζ L v +
        ((2*δ)^i.α+ε)*length v + unitPrice i 0 (lost g ψ ν δ ζ L v) := by
  filter_upwards [small_pos,P₀.kept_mass D₀ i D δ ζ he] with L hL hl u a b v V hu
  have hp := (wt_mem V.input).1
  have hh : 0 ≤ length v := mul_nonneg hp v.pos.le
  have h₀ : 0 ≤ (2*δ)^i.α := Real.rpow_nonneg (by positivity) _
  have h₁ : 0 ≤ unitPrice i 0 (lost g ψ ν δ ζ L v) := by
    cases i with
    | ends => exact le_rfl
    | interval =>
      change 0 ≤ lost g ψ ν δ ζ L v
      unfold lost
      split <;> first | exact hh | exact le_rfl
  rcases hp.eq_or_lt with h|h
  · unfold retained
    split <;> simp only [mass,length,← h,zero_mul,mul_zero,add_zero,zero_add] <;> exact h₁
  unfold retained
  split
  next hx =>
    exact (hl V h hx).trans (by
      linarith only [mul_nonneg h₀ hh,h₁])
  next hx =>
    by_cases hv : Exposed (legX v) δ L (length v)
    · cases i with
      | ends => exact False.elim (hx ⟨hv,endpoint_slope hu h⟩)
      | interval =>
        have h₂ : ¬ Matching g ψ (legX v) ν ζ L (length v) (activeSlope u) :=
          fun h' => hx ⟨hv,h'⟩
        have h₃ : v.On (fun p => lowMoment .interval L p ≤ 1) := V.x.imp fun p ha =>
          Real.rpow_le_one (by positivity) ((div_le_one hL).mpr ha) (Kind.αpos _).le
        have h₄ := mul_le_mul_of_nonneg_left (v.integral_le (cont_low _ _) h₃) h.le
        rw [mul_one] at h₄
        rw [unitPrice,lost,ite_eq_left (And.intro hv h₂)]
        rw [zero_add]
        exact h₄.trans (le_add_of_nonneg_left (mul_nonneg (add_nonneg h₀ he.le) hh))
    exact (hidden J₀ i hL V P₀.small h hv).trans (by linarith only [mul_nonneg he.le hh,h₁])

theorem Setup.retained_mass (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D ζ : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G i.allows a b}, Word J₀ D r L w →
      w.mass i L ≤ total (retained i g ψ ν δ ζ L) w + ((2*δ)^i.α+ε)*w.clock +
        unitPrice i 0 (total (lost g ψ ν δ ζ L) w) := by
  filter_upwards [P₀.account D₀ i D ζ hδ he] with L hl a b w W
  induction w with
  | nil => cases i <;> simp [Trip.mass,Trip.clock,Trip.active,Trip.total,total,unitPrice]
  | @cons a b c u hu v w ih =>
    obtain ⟨V,W'⟩ := W.split
    have h₁ := ih W'
    have h₂ := hl V hu
    have he' (x y : ℝ) : unitPrice i 0 (x+y) = unitPrice i 0 x+unitPrice i 0 y := by
      cases i <;> simp [unitPrice]
    rw [Trip.mass,Trip.active_cons,← Trip.mass,total,total,he',Trip.clock_cons]
    unfold length at h₂
    linarith only [h₁,h₂]

theorem Setup.shortfall (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (hD : 0 < D) (B : ℝ) (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G i.allows a b}, Word J₀ D r L w → w.clock = L →
      (w.liveCount:ℝ)*L^(gamma k i) ≤ B →
      L*(w.normA i L-((2*δ)^i.α+ε)) ≤ total (retained i g ψ ν δ ζ L) w := by
  filter_upwards [small_pos,P₀.retained_mass D₀ i D ζ hδ (half_pos he),
    P₀.negligible D₀ hD B hδ hd hζ (half_pos he)] with L hL hm hl a b w W hc hb
  have h₁ := hm W
  rw [hc,w.mass_eq i hL] at h₁
  have h₂ : unitPrice i 0 (total (lost g ψ ν δ ζ L) w) ≤ ε/2*L := by
    cases i with
    | ends => exact (mul_pos (half_pos he) hL).le
    | interval => exact hl W hb
  linarith only [h₁,h₂]

end Selection

end Switching.Two.Paper
