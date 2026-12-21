module
public import MCSSStatementBase

public import PaperTraceClock

@[expose] public section

/-! Equicontinuity, a.e. differential estimates and the L² estimate
in the scalar comparison, in the units of the limiting-curve argument. -/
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
variable {w₀ : Trip G α₀ 0 p₀}

namespace ScalarRead


def scaledX (L : ℝ) (w : Trip G α₀ 0 p₀) (t : ℝ) := (w.read (L*t)).1/L

variable (B₀ : ScalarRead g ψ c ν L K w₀)
include B₀

theorem trace (hL : 0 < L) (ht : t ∈ Domain) :
    w₀.Trace (L*t) (w₀.read (L*t)) := by
  apply w₀.read_trace
  rw [B₀.clock]
  exact ⟨mul_nonneg hL.le ht.1,mul_le_of_le_one_right hL.le ht.2⟩

theorem unique {p p' : State} (h : w₀.Trace s p) (h' : w₀.Trace s p') :
    transverse ψ p = transverse ψ p' := by
  have ha := B₀.lip h h'
  rw [sub_self,abs_zero,mul_zero] at ha
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ha)

theorem uniform (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    LipschitzOnWith (K/c).toNNReal (scaledY ψ c L w₀) Domain := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity),
    scaledY,scaledY,← sub_div,abs_div,abs_of_pos (show 0 < c*L^2 by positivity)]
  have h := B₀.lip (B₀.trace hL ht) (B₀.trace hL hs)
  rw [← mul_sub,abs_mul,abs_of_pos hL] at h
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem derivative (hc : 0 < c) (hL : 0 < L) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      |deriv (scaledY ψ c L w₀) t-2*ν*scaledX L w₀ t| ≤ K/c*L := by
  filter_upwards [B₀.diff] with t ht h
  let p := w₀.read (L*t)
  have hr := (B₀.trace hL (Ioo_subset_Icc_self h)).on B₀.rate
  rw [(ht h).deriv,scaledX,show g p.1 (transverse ψ p)/(c*L)-2*ν*(p.1/L) =
      (g p.1 (transverse ψ p)-2*c*ν*p.1)/(c*L) by field_simp]
  rw [abs_div,abs_of_pos (mul_pos hc hL)]
  exact (div_le_div_of_nonneg_right hr (by positivity)).trans (le_of_eq (by field_simp))

theorem error (hc : 0 < c) (hL : 0 < L) (ht : t ∈ Domain) :
    (scaledY ψ c L w₀ t-(scaledX L w₀ t)^2)^2 ≤
      2*(K/c)^2*L^2+2/(c^2*L^4)*errSq (w₀.read (L*t)) := by
  let p := w₀.read (L*t)
  have hh : |ψ p.1-c*p.1^2| ≤ K*L^3 := (B₀.trace hL ht).on B₀.cubic
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h₀
  have h₁ : (transverse ψ p-c*p.1^2)^2 ≤ 2*((K*L^3)^2+errSq p) := by
    rw [transverse,show ψ p.1+p.2.1-c*p.1^2=ψ p.1-c*p.1^2+p.2.1 by ring]
    exact add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ le_rfl) (by norm_num))
  have he : scaledY ψ c L w₀ t-(scaledX L w₀ t)^2 =
      (transverse ψ p-c*p.1^2)/(c*L^2) := by unfold scaledY scaledX p; field_simp
  rw [he,div_pow]
  exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans
    (le_of_eq (by unfold p; field_simp))

theorem l2 (hα : ∀ {u}, α₀ u → PC u) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    IntervalIntegrable (fun t => (scaledY ψ c L w₀ t-(scaledX L w₀ t)^2)^2) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, (scaledY ψ c L w₀ t-(scaledX L w₀ t)^2)^2) ≤
      2*(K/c)^2*L^2+2/(c^2*L^4)*(w₀.energy/L) := by
  have hy := (B₀.uniform hc hK hL).continuousOn.intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hx := (w₀.unit_integral hα (f := fun p => (p.1/L)^2)
    (by fun_prop) hL B₀.clock).1
  obtain ⟨hi,he⟩ := w₀.unit_integral hα cont_err hL B₀.clock
  have h₀ : IntervalIntegrable (fun _ => 2*(K/c)^2*L^2) volume 0 1 := intervalIntegrable_const
  have h₁ := hi.const_mul (2/(c^2*L^4))
  have ha : AEStronglyMeasurable (fun t => (scaledY ψ c L w₀ t-(scaledX L w₀ t)^2)^2)
      (volume.restrict (Ioc 0 1)) := (hy.sub hx).aestronglyMeasurable.pow 2
  obtain ⟨hf,hb⟩ := integral_bound ha (h₀.add h₁) (fun t ht => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact B₀.error hc hL ht)
  rw [intervalIntegral.integral_add h₀ h₁,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,he,sub_zero,smul_eq_mul,one_mul] at hb
  exact ⟨hf,(le_abs_self _).trans hb⟩

theorem l2_small (hα : ∀ {u}, α₀ u → PC u) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L)
    (h₀ : L ≤ 1) (hk : 4 ≤ k) (hC : 0 < C) (he : w₀.energy ≤ C*L^(2*k+1)) :
    (∫ t in (0:ℝ)..1, (scaledY ψ c L w₀ t-(scaledX L w₀ t)^2)^2) ≤
      (2*(K/c)^2+2*C/c^2)*L^2 := by
  have h₁ := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hL.le h₀ (by omega : 7 ≤ 2*k+1)) hC.le)
  apply (B₀.l2 hα hc hK hL).2.trans
  rw [add_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hL.le)
    (by positivity : 0 ≤ 2/(c^2*L^4))).trans (le_of_eq (by field_simp))

end ScalarRead

end Switching.Two.Paper
