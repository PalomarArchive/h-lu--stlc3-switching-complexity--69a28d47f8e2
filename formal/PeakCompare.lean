module
public import MCSSStatementBase

public import PeakScale
public import ClockResults
public import SharpResults

@[expose] public section

/-! Quantitative comparison at bounded switch budgets and the lack of
a universal power bound when polynomial degree may increase. -/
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


theorem Kind.power_ratio (i : Kind) (hk : 4 ≤ k)
    (hr : 0 < r) (hr' : r ≤ L) (ht : L ≤ T) (hM : 0 < M)
    (h₁ : δ ≤ (N:ℝ)^i.power*L*r^(2*k-(i.j+2)))
    (h₂ : (N:ℝ)*T^(gamma k i) ≤ M) : δ/M^i.power*T ≤ r := by
  have hL := hr.trans_le hr'
  have hT := hL.trans_le ht
  obtain ⟨hn,hn',_⟩ := i.residual_power hk
  let n := 2*k-(i.j+2)-1
  have h₀ : 2*k-(i.j+2) = n+1 := by unfold n; omega
  have h₃ : timePower k i = n+1+1 := by omega
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ i.power
  rw [gamma_power k i hT,h₃,pow_succ,pow_succ T n] at h₄
  rw [h₀,pow_succ] at h₁
  have h₅ : (N:ℝ)^i.power*L*(r^n*r) ≤ (N:ℝ)^i.power*T*(T^n*r) := by gcongr; exact hr'.trans ht
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₅) hT.le,mul_le_mul_of_nonneg_right h₄ hr.le]

theorem ScaleLaw.compare (h : ScaleLaw F k i) (hk : 4 ≤ k) (hM : 0 < M) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
    ∀ᶠ T in 𝓝[>] 0, ∀ {z L : ℝ} (w : Trip F i.allows 0 (0,0,z)),
      z < 0 → w.time = 2*L → L ≤ T → (w.liveCount:ℝ)*T^(gamma k i) ≤ M →
      ∀ r, w.Peak r → c₀*T ≤ r ∧ r ≤ L ∧
        c₁ ≤ (w.liveCount:ℝ)*L^(gamma k i) ∧ (w.liveCount:ℝ)*L^(gamma k i) ≤ M := by
  obtain ⟨δ,hδ,h₀⟩ := h
  refine ⟨δ/M^i.power,δ^((i.power:ℝ)⁻¹),by positivity,Real.rpow_pos_of_pos hδ _,?_⟩
  filter_upwards [small_uniform h₀ 1] with T h₁ z L w hz ht hl hq r hp
  have hL : 0 < L := by
    have h₂ : 0 < w.time := by
      apply w.time_pos_iff.mpr
      cases w with
      | nil => simp at hz
      | cons => exact Nat.succ_pos _
    linarith only [ht,h₂]
  obtain ⟨hr,hr',_,ha,hb⟩ := h₁ L hL (by simpa using hl) w hz ht r hp
  refine ⟨i.power_ratio hk hr hr' hl hM ha hq,hr',?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (kind_pos i).ne' (by positivity)
    rwa [Real.rpow_inv_natCast_pow hδ.le (kind_pos i).ne']
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hl (gamma_pos hk i).le)
    (by positivity)).trans hq

theorem Family.unbounded (R : ℝ) :
    ∃ k : ℕ, 4 ≤ k ∧ R < (k:ℝ)-2 ∧ R < ((k:ℝ)-3)/2 ∧
      SharpLaw (Family.fields k) End ((k:ℝ)-2) (2*k+1) 2
        (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
      SharpLaw (Family.fields k) PC (((k:ℝ)-3)/2) (2*k+1) 4
        (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*|R|+4)
  have h : 4 ≤ k := by exact_mod_cast (by linarith [abs_nonneg R] : (4:ℝ) ≤ k)
  exact ⟨k,h,by linarith [le_abs_self R,abs_nonneg R],by linarith [le_abs_self R],
    Family.sharp k h⟩

end Switching.Two
