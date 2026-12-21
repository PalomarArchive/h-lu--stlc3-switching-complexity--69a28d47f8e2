module
public import MCSSStatementBase

public import PaperPhysicalRecovery
public import ActiveDuration

@[expose] public section

/-! The integer charge in Section 5 includes all three closing pieces. Keep the strict inequality after rounding and the physical list of control values. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

open Physical

def charge (i : Kind) (q : ℕ) : ℕ :=
  match i with
  | .ends => 2*q+3
  | .interval => q+3

theorem charge_cast (i : Kind) (n : ℕ) :
    (charge i n:ℝ) = i.m*n+3 := by
  cases i <;> simp [charge, Kind.m]

theorem strict_charge (hk : 4 ≤ k)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    (hs : 0 < s) (hy : i.m*μ < y*s^(gamma k i)) :
    ∀ᶠ T in 𝓝[>] 0, ∀ n : ℕ, y ≤ (n:ℝ)*T^(gamma k i) → charge i (N (s*T)) < n := by
  have hb := (hN.const_mul i.m).add ((small_gamma hk i).const_mul 3)
  rw [mul_zero,add_zero] at hb
  filter_upwards [small_pos,small_uniform (hb.eventually_lt_const hy) s] with T hT h₂ n hn
  have hL := mul_pos hs hT
  rw [← Nat.cast_lt (α := ℝ),charge_cast]
  apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hL (gamma k i)).le
  rw [add_mul,mul_assoc]
  apply (h₂ _ hL le_rfl).trans_le
  rw [Real.mul_rpow hs.le hT.le,mul_comm (s^_),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos hs _).le

theorem Realization.strict_budget (p : Realization F G i k ν β d E N W V U₀ B K)
    (hc : ClosingLaw F ξ) (hξ : SectionLaw ξ) (hk : 4 ≤ k)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    (hs : 0 < s) (hδ : 0 < δ) (ht : (2+δ)*s ≤ 1) (hy : i.m*μ < y*s^(gamma k i))
    (hr : 0 < r) (hr' : r < (d*Bstar ν k-E)*s^(2*k+1)) :
    ∀ᶠ T in 𝓝[>] 0, ∀ n : ℕ, y ≤ (n:ℝ)*T^(gamma k i) →
      charge i (N (s*T)) < n ∧ Prefix (U₀ (s*T)) T (charge i (N (s*T))) (r*T^(2*k+1)) := by
  have hp := pow_pos hs (2*k+1)
  have hf := p.fill hξ hc hk (div_pos hr hp) ((div_lt_iff₀ hp).mpr hr') hδ
  filter_upwards [small_pos,small_uniform hf s,strict_charge hk hN hs hy] with T hT h₁ h₂ n hn
  refine ⟨h₂ n hn,?_⟩
  have hu : (2+δ)*(s*T) ≤ T := by
    rw [← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right ht hT.le
  have hh := h₁ _ (mul_pos hs hT) le_rfl _ (charge i (N (s*T))) hu
    (charge_cast i (N (s*T))).ge
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hh
  exact hh

theorem SampleLaw.strict_recovery {ι : Type} [DecidableEq ι] {Z : ι → State → State}
    {jP jM : ι} (p : SampleLaw F M g H ψ k c ν ν₁ β d)
    (hc : ClosingLaw F ξ) (hξ : SectionLaw ξ)
    (D₀ : Coding Z F i.allows) (hz : ∀ j, Continuous (Z j))
    (hp : D₀.code jP = 1) (hm : D₀.code jM = -1)
    (hx : Cstar ν d (price c ν ν₁ β i) k i < x) (hy : x < y) (hr : 0 < r)
    (hr' : r < radiusProfile (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i) i.power x) :
    let μ := sampleRate k i x
    let q := blocks k i μ
    ∃ (s : ℝ) (f : ℝ → ℝ) (P : ℝ≥0) (W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0)
      (V : ℝ → ReturnWord (centered M ψ) i) (U : ℝ → ReturnWord F i)
      (B : ℝ) (R : ℝ → List (ι × ℝ)),
      0 < s ∧ s < 1/2 ∧ Density f ∧ LipschitzOnWith P f (Icc 0 1) ∧
      Sampled (centered M ψ) g ψ f q k c ν ν₁ i W ∧
      Schedules D₀ k ν d (price c ν ν₁ β i/μ^i.power * expense ν i f) B q W V U R ∧
      ∀ᶠ T in 𝓝[>] 0, ∀ n : ℕ, y ≤ (n:ℝ)*T^(gamma k i) →
        charge i (q (s*T)) < n ∧
        FixedTail Z jP jM (R (s*T)) (0,(U (s*T)).e,(U (s*T)).z) T
          (charge i (q (s*T))) (r*T^(2*k+1)) := by
  intro μ q
  have hk := p.1.order
  have hν := p.1.signs.2.1.1
  have hd := p.1.signs.2.2.2.2
  have hK := p.1.price_positive i
  have hx' := (Cstar_pos hν hd hK k i).trans hx
  have hμ : 0 < μ := div_pos (mul_pos hx' (Real.rpow_pos_of_pos (by norm_num) _)) i.mpos
  have hN := block_limit hk i hμ
  obtain ⟨f,P,s,δ,hf,hP,hs,hδ,ht,hq,hb⟩ := sample_tune hk hν hd hK hx hy hr'
  obtain ⟨W,hw,V,U,B,K,hu⟩ := p.2 i μ q hμ hN f P hf hP
  obtain ⟨R,hR⟩ := hu.write D₀ hz
  refine ⟨s,f,P,W,V,U,B,R,hs,by linarith only [ht,mul_pos hδ hs],hf,hP,hw,hR,?_⟩
  filter_upwards [hu.strict_budget hc hξ hk hN hs hδ ht hq hr hb] with T ht' n hn
  obtain ⟨hl,hf'⟩ := ht' n hn
  exact ⟨hl,hf'.fixed D₀ hz hp hm (hR.segments _).2.1⟩

end Switching.Two.Paper
