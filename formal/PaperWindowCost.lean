module
public import MCSSStatementBase

public import PaperSelection

@[expose] public section

/-! Apply the sharp signed profile inequalities to the exact
integrating factor on a whole active piece or any internal interval. -/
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

namespace ArcData
variable (W : ArcData g ψ X E K L h b)
include W


theorem factor_cont : ContinuousOn (weight (alongCoeff g ψ X E)) (Icc 0 h) :=
  weight_cont W.active.pos (W.active.coeff_cont W.patch)

theorem residual_cont : ContinuousOn (weightedError g ψ X E) (Icc 0 h) :=
  W.factor_cont.mul W.active.econt

theorem rate_cont : ContinuousOn (weightedRate g ψ X E b) (Icc 0 h) := by
  have h₁ : ContinuousOn (fun t => deriv ψ (X t)) (Icc 0 h) := fun t ht =>
    (W.patch t ht).curve.deriv.continuousAt.comp_continuousWithinAt (f := X) (W.active.xcont t ht)
  have h₂ : ContinuousOn (fun t => velocity g ψ (X t)) (Icc 0 h) := fun t ht =>
    (W.patch t ht).speed.continuousAt.comp_continuousWithinAt (f := X) (W.active.xcont t ht)
  exact (W.factor_cont.mul h₁).mul (h₂.sub continuousOn_const)

theorem factor_bound (hL : 2*L ≤ 1/K) (ht : t ∈ Icc 0 h) :
    |weight (alongCoeff g ψ X E) t-1| ≤ 4*K*L := by
  have hK := W.constant
  exact (Active.integrating_bound W.patch hK (W.time.trans hL) ht).trans
    (by linarith only [mul_le_mul_of_nonneg_left W.time hK.le])

theorem weighted_bound (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ R) :
    (∫ t in (0:ℝ)..h, (weightedError g ψ X E t)^2) ≤ R^2*(∫ t in (0:ℝ)..h, (E t)^2) := by
  have hp := W.active.pos
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hp.le
    ((W.residual_cont.pow 2).intervalIntegrable_of_Icc hp.le)
    ((continuousOn_const.mul (W.active.econt.pow 2)).intervalIntegrable_of_Icc hp.le)
  intro t ht
  change (weight (alongCoeff g ψ X E) t*E t)^2 ≤ R^2*(E t)^2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos _ _).le (hw t ht) 2)
    (sq_nonneg _)

theorem linear (ha : 0 ≤ a) (hab : a < t) (ht : t ≤ h)
    (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ R)
    (hs : Profile.SignedBelow a t σ B (weightedRate g ψ X E b)) :
    B^2*(t-a)^3/12 ≤ R^2*(∫ s in (0:ℝ)..h, (E s)^2) := by
  apply le_trans _ (W.weighted_bound hw)
  have h₁ := (Profile.linear_bound hab (W.residual_cont.mono (Icc_subset_Icc ha ht))
    (fun s hs => W.active.integrating W.patch (Ioo_subset_Ioo ha ht hs)) hs).1
  exact h₁.trans (intervalIntegral.integral_mono_interval ha hab.le ht
    (Eventually.of_forall fun s => sq_nonneg _) ((W.residual_cont.pow 2).intervalIntegrable_of_Icc
      W.active.pos.le))

theorem quadratic (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ R)
    (hs : Profile.SignedBelow 0 h σ B (weightedSecond g ψ X E b)) :
    B^2*h^5/720 ≤ R^2*(∫ s in (0:ℝ)..h, (E s)^2) := by
  have h₁ := (Profile.quadratic_bound W.active.pos W.residual_cont W.rate_cont
    (fun s hs => W.active.integrating W.patch hs)
    (fun s hs => W.active.second W.patch hs) hs).1
  rw [sub_zero] at h₁
  exact h₁.trans (W.weighted_bound hw)

theorem linear_abs (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ h)
    (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ R)
    (hB : 0 < B) (hs : ∀ s ∈ Icc a t, B ≤ |weightedRate g ψ X E b s|) :
    B^2*(t-a)^3/12 ≤ R^2*(∫ s in (0:ℝ)..h, (E s)^2) := by
  have hn (s : ℝ) (hs' : s ∈ Icc a t) : weightedRate g ψ X E b s ≠ 0 :=
    abs_pos.mp (hB.trans_le (hs _ hs'))
  have hc := W.rate_cont.mono (Icc_subset_Icc ha ht)
  have hi := left_mem_Icc.mpr hat.le
  rcases lt_or_gt_of_ne (hn a hi) with h|h
  · apply W.linear ha hat ht hw (σ := -1)
    refine ⟨by norm_num,hB.le,?_⟩
    intro s hs'
    have hi' := Ioo_subset_Icc_self hs'
    have hh : weightedRate g ψ X E b s < 0 := by
      by_contra! hz
      obtain ⟨x,hx,he⟩ := isPreconnected_Icc.intermediate_value hi hi' hc ⟨h.le,hz⟩
      exact hn _ hx he
    simpa [abs_of_neg hh] using hs _ hi'
  apply W.linear ha hat ht hw (σ := 1)
  refine ⟨by norm_num,hB.le,?_⟩
  intro s hs'
  have hi' := Ioo_subset_Icc_self hs'
  have hh : 0 < weightedRate g ψ X E b s := by
    by_contra! hz
    obtain ⟨x,hx,he⟩ := isPreconnected_Icc.intermediate_value hi' hi hc ⟨hz,h.le⟩
    exact hn _ hx he
  simpa [abs_of_pos hh] using hs _ hi'

end ArcData

end Selection

end Switching.Two.Paper
