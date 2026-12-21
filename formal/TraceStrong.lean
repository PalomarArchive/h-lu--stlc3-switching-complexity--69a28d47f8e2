module
public import MCSSStatementBase

public import TraceSigned
public import TraceRead
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! Strong convergence on the fixed active interval. This uses the
actual right-hand reading of the clock rather than a distributional proxy. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}
variable {C : Alphabet} {a₀ b₀ c₀ q q' : State} {u s t : ℝ}
open MeasureTheory
variable {χ : ℝ → ℝ} {r : ℝ}

theorem diff_charge (hχ : Continuous χ) (hz : χ 0 = 0) (H : ℝ) (he : 0 < ε) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H,
      ∀ z ∈ Domain, |y-z| ≤ δ → |χ (x-z)| ≤ ε+M*(y-x)^4 := by
  let S := Icc 0 H ×ˢ Icc 0 H ×ˢ Domain
  let f := fun p : State => |χ (p.1-p.2.2)|
  let g := fun p : State => (p.2.1-p.1)^4+|p.2.1-p.2.2|
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h₁ : Continuous f := by unfold f; fun_prop
  have h₂ : Continuous g := by unfold g; fun_prop
  have h₃ (p : State) (_ : p ∈ S) (hp : g p ≤ 0) : f p ≤ 0 := by
    unfold g at hp
    have h₄ : 0 ≤ (p.2.1-p.1)^4 := by positivity
    have h₅ : p.2.1 = p.1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      (show (p.2.1-p.1)^4 = 0 by linarith only [hp,h₄,abs_nonneg (p.2.1-p.2.2)]))
    have h₆ := sub_eq_zero.mp (abs_nonpos_iff.mp
      (show |p.2.1-p.2.2| ≤ 0 by linarith only [hp,h₄]))
    simp [f,← h₅,← h₆,hz]
  obtain ⟨M,hM,hb⟩ := compact_charge hs h₁.continuousOn h₂.continuousOn
    (by intros; unfold g; positivity) h₃ (half_pos he)
  refine ⟨M,ε/2/M,hM,by positivity,?_⟩
  intro x hx y hy z hz' h
  have h₄ := hb (x,y,z) ⟨hx,hy,hz'⟩
  simp only [f,g] at h₄
  linarith only [h₄,(le_div_iff₀ hM).mp h]

theorem integral_bound {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)))
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ t ∈ Domain, |f t| ≤ g t) :
    IntervalIntegrable f volume 0 1 ∧ |∫ t in (0:ℝ)..1, f t| ≤ ∫ t in (0:ℝ)..1, g t := by
  have hi : IntervalIntegrable f volume 0 1 := by
    apply hg.mono_fun
    · rwa [uIoc_of_le zero_le_one]
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (h t (Ioc_subset_Icc_self ht)).trans (le_abs_self _)
  exact ⟨hi,(intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hi.abs hg h)⟩

namespace NegativeWords




def absX (S : NegativeWords F i) (n : ℕ) (t : ℝ) := |S.X n t|

theorem read_tests (S : NegativeWords F i) (J : Shape F k) :
    ∀ᶠ n in atTop, ∀ χ : ℝ → ℝ, Continuous χ →
      IntervalIntegrable (fun t => χ (S.absX n t)) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, χ (S.absX n t)) = (S.trip n).test (S.L n) χ := by
  filter_upwards [S.descents J] with n hn χ hχ
  simpa only [absX,X,abs_div,abs_of_pos hn.pos,Trip.test] using
    (S.trip n).unit_integral hn.pc (f := fun q => χ (|q.1|/S.L n))
      (by fun_prop) hn.pos hn.clock

theorem Approximates.strong (h : S.Approximates J Q) (hg : Curve J.ν Q)
    (hχ : Continuous χ) (hz : χ 0 = 0) :
    (∀ᶠ n in atTop, IntervalIntegrable (fun t => χ (S.absX n t-Q t)) volume 0 1) ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..1, χ (S.absX n t-Q t)) atTop (𝓝 0) := by
  have hb (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      IntervalIntegrable (fun t => χ (S.absX n t-Q t)) volume 0 1 ∧
      |∫ t in (0:ℝ)..1, χ (S.absX n t-Q t)| < ε := by
    have h₀ : 0 < ε/3 := by positivity
    obtain ⟨M,δ,hM,hδ,hh⟩ := diff_charge hχ hz J.cover h₀
    have hcap := J.cap_pos
    have hk := J.order
    have hc := J.cpos
    have h₁ := small_pow (M*J.cap) (show 0 < ε/3*J.c₀^2 by positivity) (show 5 < 2*k+1 by omega)
    filter_upwards [S.descents J,h _ hδ,S.small.eventually h₁,S.read_tests J] with n hw h₂ h₃ ht
    let L := S.L n
    let w := S.trip n
    let K := M/(J.c₀^2*L^4)
    have hL : 0 < L := hw.pos
    have h₄ : K*(w.energy/L) ≤ ε/3 := by
      unfold K
      rw [← mul_div_assoc,div_le_iff₀ hL,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      change M*J.cap*L^(2*k+1) ≤ ε/3*J.c₀^2*L^5 at h₃
      have h₅ : w.energy ≤ J.cap*L^(2*k+1) := hw.energy
      linarith only [h₃,mul_le_mul_of_nonneg_left h₅ hM.le]
    have h₅ (t : ℝ) (hₜ : t ∈ Domain) :
        |χ (S.absX n t-Q t)| ≤ ε/3+K*errSq (w.read (L*t)) := by
      have hs := w.read_trace (s := L*t) (by
        rw [hw.clock]; exact ⟨mul_nonneg hL.le hₜ.1,mul_le_of_le_one_right hL.le hₜ.2⟩)
      have hq := hs.on hw.tube
      have hj : |J.scaleQ L (w.read (L*t))-Q t| ≤ δ := by
        simpa only [L,mul_div_cancel_left₀ _ hw.pos.ne'] using h₂ hs
      rw [absX,X,abs_div,abs_of_pos hw.pos]
      apply (hh _ ⟨by positivity,hq.X hL⟩ _ ⟨Real.sqrt_nonneg _,hq.Q hL⟩ _ (hg.range hₜ) hj).trans
      unfold K
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (J.gap _ hL) hM.le)
    have ha : AEStronglyMeasurable (S.absX n) (volume.restrict (Ioc 0 1)) :=
      (ht id continuous_id).1.aestronglyMeasurable
    obtain ⟨hi,he'⟩ := w.unit_integral hw.pc cont_err hL hw.clock
    have h₆ : IntervalIntegrable (fun _ => ε/3) volume 0 1 := intervalIntegrable_const
    obtain ⟨hf,hb⟩ := integral_bound
      (hχ.comp_aestronglyMeasurable (ha.sub hg.cont.aestronglyMeasurable))
      (h₆.add (hi.const_mul K)) h₅
    rw [intervalIntegral.integral_add h₆ (hi.const_mul K),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,he',sub_zero,smul_eq_mul,one_mul] at hb
    exact ⟨hf,hb.trans_lt (show ε/3+K*(w.energy/L) < ε by linarith only [h₄,he])⟩
  refine ⟨(hb 1 one_pos).mono (fun _ hn => hn.1),Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [hb ε he] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn.2

theorem Approximates.power (h : S.Approximates J Q) (hg : Curve J.ν Q) (hr : 0 < r) :
    (∀ᶠ n in atTop, IntervalIntegrable (fun t => |S.absX n t-Q t|^r) volume 0 1) ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.absX n t-Q t|^r) atTop (𝓝 0) :=
  h.strong hg ((Real.continuous_rpow_const hr.le).comp continuous_abs)
    (by simp [Real.zero_rpow hr.ne'])

theorem Approximates.in_measure (h : S.Approximates J Q) (hg : Curve J.ν Q) :
    TendstoInMeasure (volume.restrict Domain) S.absX atTop Q := by
  have hh := ENNReal.tendsto_ofReal (h.strong hg continuous_abs (abs_zero : |(0:ℝ)| = 0)).2
  rw [ENNReal.ofReal_zero] at hh
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  apply hh.congr'
  filter_upwards [S.read_tests J] with n ht
  have hi : IntervalIntegrable (S.absX n - Q) volume 0 1 :=
    (ht id continuous_id).1.sub (hg.cont.intervalIntegrable _ _)
  have he : volume.restrict Domain = volume.restrict (Ioc (0:ℝ) 1) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [he,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi.1, intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem Approximates.moments (h : S.Approximates J Q) (hg : Curve J.ν Q) (hr : 0 < r) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^r) atTop (𝓝 (moment Q r)) := by
  apply ((h.converges hg).moment hr).congr'
  filter_upwards [S.read_tests J] with n ht
  exact (ht _ (Real.continuous_rpow_const hr.le)).2.symm

end NegativeWords

end Switching.Two
