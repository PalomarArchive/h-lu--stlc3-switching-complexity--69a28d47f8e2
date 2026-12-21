module
public import MCSSStatementBase

public import PaperPrefix

@[expose] public section

/-! At time 2L the scaled active count is x 2^(-γ)/m.
Fix the density regularization before sending L to zero. -/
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
variable {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def sampleRate (k : ℕ) (i : Kind) (x : ℝ) := x*(1/2:ℝ)^(gamma k i)/i.m

theorem sampleRate_power (k : ℕ) (i : Kind) (x : ℝ) :
    (sampleRate k i x)^i.power = activeBudget k i x := by
  have hp : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  rw [sampleRate,div_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),
    gamma,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast,div_pow,one_pow,activeBudget]
  ring

theorem sampled_value (hν : 0 < ν) (hd : 0 < d) (hK : 0 < K)
    (hx : Cstar ν d K k i < x) :
    (d*Bstar ν k-K/(sampleRate k i x)^i.power*(Astar ν i)^i.j)*(1/2:ℝ)^(2*k+1) =
      radiusProfile (Rstar ν d k) (Cstar ν d K k i) i.power x := by
  have hc := Cstar_pos hν hd hK k i
  have hx' := hc.trans hx
  have hm := i.mpos
  have hb := Bstar_pos hν k
  have h : (Cstar ν d K k i/x)^i.power < 1 :=
    pow_lt_one₀ (div_pos hc hx').le ((div_lt_one hx').mpr hx) (kind_pos i).ne'
  rw [profile_pos_formula hx',max_eq_right (sub_nonneg.mpr h.le),sampleRate_power,
    div_pow (Cstar ..),Cstar_pow hν hd hK,criticalPower,activeBudget,Rstar,div_pow,one_pow]
  field_simp

theorem sample_tune (hk : 4 ≤ k) (hν : 0 < ν) (hd : 0 < d) (hK : 0 < K)
    (hx : Cstar ν d K k i < x) (hy : x < y)
    (hr : r < radiusProfile (Rstar ν d k) (Cstar ν d K k i) i.power x) :
    ∃ (f : ℝ → ℝ) (P : ℝ≥0) (s δ : ℝ), Density f ∧ LipschitzOnWith P f (Icc 0 1) ∧
      0 < s ∧ 0 < δ ∧ (2+δ)*s ≤ 1 ∧ i.m*sampleRate k i x < y*s^(gamma k i) ∧
      r < (d*Bstar ν k-K/(sampleRate k i x)^i.power*expense ν i f)*s^(2*k+1) := by
  let μ := sampleRate k i x
  let D := fun ε => d*Bstar ν k-K/μ^i.power*expense ν i (i.normalized ν ε)
  have hD : Tendsto (fun ε => D ε*(1/2:ℝ)^(2*k+1)) (𝓝[>] 0)
      (𝓝 (radiusProfile (Rstar ν d k) (Cstar ν d K k i) i.power x)) := by
    rw [← sampled_value hν hd hK hx]
    exact ((tendsto_const_nhds.sub ((i.normalized_limit hν).const_mul _)).mul_const _)
  obtain ⟨ε,hε,h₀⟩ := (small_pos.and (hD.eventually_const_lt hr)).exists
  obtain ⟨P,hP⟩ := i.normalized_lip hν hε
  have hv := (by norm_num : (0:ℝ) < 1/2)
  have hm : i.m*μ < y*(1/2:ℝ)^(gamma k i) := by
    rw [show μ = x*(1/2:ℝ)^(gamma k i)/i.m by rfl,mul_div_cancel₀ _ i.mpos.ne']
    exact mul_lt_mul_of_pos_right hy (Real.rpow_pos_of_pos hv _)
  have hc : Continuous (fun s : ℝ => y*s^(gamma k i)) :=
    continuous_const.mul (Real.continuous_rpow_const (gamma_pos hk i).le)
  have he : Continuous (fun s : ℝ => D ε*s^(2*k+1)) := by fun_prop
  have ht : ∀ᶠ s in 𝓝[<] (1/2:ℝ), s < 1/2 ∧ 0 < s ∧ i.m*μ < y*s^(gamma k i) ∧
      r < D ε*s^(2*k+1) := by
    apply (show ∀ᶠ s in 𝓝[<] (1/2:ℝ), s < 1/2 from self_mem_nhdsWithin).and
    exact ((eventually_gt_nhds hv).and ((hc.continuousAt.eventually (lt_mem_nhds hm)).and
      (he.continuousAt.eventually (lt_mem_nhds h₀)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs',hs,h₁,h₂⟩ := ht.exists
  exact ⟨_,P,s,1/s-2,i.normalized_density hν hε,hP,hs,
    sub_pos.mpr ((lt_div_iff₀ hs).mpr (by linarith)),
    by rw [add_sub_cancel,div_mul_cancel₀ _ hs.ne'],h₁,h₂⟩

end Switching.Two.Paper
