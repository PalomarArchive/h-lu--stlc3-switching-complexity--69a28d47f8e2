module
public import MCSSStatementBase

public import PaperJoin
public import DensityTent

@[expose] public section

/-! Uniform convergence to the triangular function, on the full
two-valued graph at the joining time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
variable {v X Y : ℝ → ℝ} {r K L s t : ℝ}


/-- The independent variable is active time. Both one-sided values
are retained when t = s. -/
def Sample (X : ℝ → ℝ) (L s t x : ℝ) : Prop :=
  (t ≤ s ∧ x = X t) ∨ (s ≤ t ∧ x = X (t-L))

theorem Sample.parameter {x : ℝ} (h : Sample X L s t x) (ht : t ∈ Icc 0 L) :
    ∃ y : ℝ, |y| ≤ L ∧ x = X y ∧ abs (|y|-min t (L-t)) ≤ 2*|s-L/2| := by
  have h₁ := le_abs_self (s-L/2)
  have h₂ := neg_le_abs (s-L/2)
  have h₃ := abs_nonneg (s-L/2)
  rcases h with ⟨ha,hx⟩|⟨ha,hx⟩
  · refine ⟨t,by rw [abs_of_nonneg ht.1]; exact ht.2,hx,?_⟩
    rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total t (L-t) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h]; linarith
  have he : |t-L| = L-t := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  refine ⟨t-L,by rw [he]; linarith [ht.1],hx,?_⟩
  rw [he,abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
  rcases le_total t (L-t) with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]; linarith

theorem Reference.uniform {x : ℝ} (R : Reference X g ψ c ν r K) (hL : 0 < L) (hl : L ≤ r)
    (h : Join X ψ L s) (ht : t ∈ Icc 0 1) (hx : Sample X L s (L*t) x) :
    abs (|x|/L - tent ν t) ≤ (K+2*ν*(K/(c*ν^2)))*L := by
  have hv := R.active.1
  have hk := R.cost
  have hp : L*t ∈ Icc 0 L := ⟨mul_nonneg hL.le ht.1,mul_le_of_le_one_right hL.le ht.2⟩
  obtain ⟨y,hy,rfl,hz⟩ := hx.parameter hp
  have ha : abs (|X y|-ν*|y|) ≤ K*L^2 := by
    rw [← abs_of_pos hv,← abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((R.approximation _ (hy.trans hl)).trans
      (mul_le_mul_of_nonneg_left (by rw [← sq_abs y]; gcongr) hk.le))
  have hb : |ν*|y|-ν*min (L*t) (L-L*t)| ≤ ν*(2*(K/(c*ν^2)*L^2)) := by
    rw [← mul_sub,abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left
      (R.midpoint hL hl h) (by norm_num))) hv.le
  have he : tent ν t*L = ν*min (L*t) (L-L*t) := by
    rw [tent,mul_assoc,mul_comm (min _ _),mul_min_of_nonneg _ _ hL.le,mul_sub,mul_one]
  rw [show |X y|/L-tent ν t = (|X y|-tent ν t*L)/L by field_simp,abs_div,abs_of_pos hL,div_le_iff₀ hL,he]
  refine (abs_sub_le _ (ν*|y|) _).trans ?_
  linarith only [ha,hb]


theorem Data.tent_limit (D : Data g H ψ k c ν ν₁ β d) :
    ∃ X r K, Reference X g ψ c ν r K ∧ ∃ s₀ : ℝ → ℝ,
      (∀ᶠ L in 𝓝[>] 0, Join X ψ L (s₀ L) ∧ |s₀ L-L/2| ≤ K/(c*ν^2)*L^2) ∧
      Tendsto (fun L => s₀ L/L) (𝓝[>] 0) (𝓝 (1/2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] 0,
        ∀ t ∈ Icc 0 1, ∀ x, Sample X L (s₀ L) (L*t) x → abs (|x|/L - tent ν t) < ε := by
  obtain ⟨X,r,K,R⟩ := D.reference
  have h (L : ℝ) : ∃ s₀, 0 < L → L ≤ r → Join X ψ L s₀ := by
    by_cases hh : 0 < L ∧ L ≤ r
    · obtain ⟨s,hs⟩ := R.join hh.1 hh.2
      exact ⟨s,fun _ _ => hs⟩
    exact ⟨0,fun hL hl => False.elim (hh ⟨hL,hl⟩)⟩
  choose s₀ hs using h
  refine ⟨X,r,K,R,s₀,?_,?_,?_⟩
  · filter_upwards [small_pos,small_lt R.radius] with L hL hl
    exact ⟨hs _ hL hl.le,R.midpoint hL hl.le (hs _ hL hl.le)⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [small_pos,small_lt R.radius,small_mul (K/(c*ν^2)) he] with L hL hl hh
    have hp := R.midpoint hL hl.le (hs _ hL hl.le)
    rw [Real.dist_eq,show s₀ L/L-1/2 = (s₀ L-L/2)/L by field_simp,
      abs_div,abs_of_pos hL,div_lt_iff₀ hL]
    exact hp.trans_lt (by linarith only [mul_lt_mul_of_pos_right hh hL])
  intro ε he
  filter_upwards [small_pos,small_lt R.radius,
    small_mul (K+2*ν*(K/(c*ν^2))) he] with L hL hl hh t ht x hx
  exact (R.uniform hL hl.le (hs _ hL hl.le) ht hx).trans_lt hh

end Switching.Two.Paper
