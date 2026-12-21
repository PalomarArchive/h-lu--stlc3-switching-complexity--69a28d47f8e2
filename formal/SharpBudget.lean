module
public import MCSSStatementBase

public import SharpNormalize

@[expose] public section

/-! From physical switch budgets to active budgets. The slack x < y
absorbs both redundant end pieces and the near-identity change of clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}


def activeBudget (k : ℕ) (i : Kind) (x : ℝ) :=
  x^i.power/(i.m^i.power*2^(timePower k i))

theorem activeBudget_pos (k : ℕ) (i : Kind) (hx : 0 < x) : 0 < activeBudget k i x := by
  have := i.mpos; unfold activeBudget; positivity

theorem small_gamma (hk : 4 ≤ k) (i : Kind) :
    Tendsto (fun T : ℝ => T^(gamma k i)) (𝓝[>] 0) (𝓝 0) := by
  have h := gamma_pos hk i
  have hc := (Real.continuous_rpow_const h.le).tendsto (0:ℝ)
  rw [Real.zero_rpow h.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

theorem budget_slack (hk : 4 ≤ k) (i : Kind) (hx : 0 ≤ x) (hxy : x < y) (hp : 1 < ρ) :
    ∃ σ : ℝ, 1 < σ ∧ σ ≤ ρ ∧ ∀ᶠ T in 𝓝[>] 0, ∀ {L : ℝ} {N : ℕ},
      0 < L → L ≤ σ/2*T → (N:ℝ)*T^(gamma k i) ≤ x →
      ((N:ℝ)+2)*L^(gamma k i) ≤ y ∧
      (((N:ℝ)+2)/i.m)^i.power*L^(timePower k i) ≤ activeBudget k i y := by
  obtain ⟨z,hz,hz'⟩ := exists_between hxy
  have hz₀ := hx.trans_lt hz
  have hy := hz₀.trans hz'
  let f := fun s : ℝ => z^i.power*(1+s)^(timePower k i)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < y^i.power := by
    simpa [f] using pow_lt_pow_left₀ hz' hz₀.le (kind_pos i).ne'
  have h₁ : ∀ᶠ s in 𝓝[>] 0, f s < y^i.power :=
    (hf.continuousAt.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hs₁,hs₂,hs₃⟩ := (small_pos.and ((small_lt one_pos).and
    ((small_lt (sub_pos.mpr hp)).and h₁))).exists
  refine ⟨1+s,by linarith,by linarith,?_⟩
  have h₂ := (small_gamma hk i).eventually
    (gt_mem_nhds (show 0 < (z-x)/2 by linarith))
  filter_upwards [small_pos,h₂] with T hT h L N hL hL' hn
  change T^(gamma k i) < (z-x)/2 at h
  have h₃ : ((N:ℝ)+2)*T^(gamma k i) ≤ z := by linarith only [h,hn]
  have hg := gamma_pos hk i
  constructor
  · have hl : L ≤ T := by linarith only [hL',mul_le_mul_of_nonneg_right hs₁.le hT.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hl hg.le)
      (by positivity)).trans (h₃.trans hz'.le)
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ i.power
  have h₅ : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  rw [mul_pow,← Real.rpow_mul_natCast hT.le,gamma,div_mul_cancel₀ _ h₅.ne',
    Real.rpow_natCast] at h₄
  have h₆ := i.mpos
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hL' (timePower k i))
    (pow_nonneg (by positivity) i.power)).trans
  change (N+2:ℝ)^i.power*T^(timePower k i) ≤ z^i.power at h₄
  have h₇ := (mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (1+s)^(timePower k i) by positivity)).trans
    hs₃.le
  unfold activeBudget
  rw [div_pow,mul_pow (a := (1+s)/2),div_pow]
  field_simp
  linarith only [h₇]

theorem Chart.counted (D : Chart G F) (J : Shape F k) (i : Kind)
    (hx : 0 ≤ x) (hxy : x < y) (hp : 1 < ρ) :
    ∀ᶠ T in 𝓝[>] 0, ∀ {N : ℕ} {z : ℝ}, (N:ℝ)*T^(gamma k i) ≤ x →
      z < 0 → (0,0,z) ∈ reach G i.allows T N →
      ∃ (L : ℝ) (w : Trip F i.allows 0 (0,0,z)) (Q : ℝ), Descent J L w ∧
        L ≤ ρ/2*T ∧ (w.len:ℝ)*L^(gamma k i) ≤ y ∧ 0 < Q ∧ (w.pieces i:ℝ) ≤ Q ∧
        Q^i.power*L^(timePower k i) ≤ activeBudget k i y := by
  obtain ⟨σ,hσ,hσ',hb⟩ := budget_slack J.order i hx hxy hp
  obtain ⟨δ,hδ,hs⟩ := J.smooth_trip
  filter_upwards [small_pos,D.descend J hσ,hb,small_mul σ hδ,small_uniform J.descent (σ/2)]
    with T hT hl h hm hd N z hn hz hq
  obtain ⟨L,w,hw,hL,hw'⟩ := hl i.pc hz hq
  have hpL := hw.pos
  obtain ⟨v,ht,hv,hp'⟩ := Trip.count i w (hs w i.pc (by linarith only [hw.time,hL,hm]))
  have hh := hd L hpL hL v i.pc hz (ht.trans hw.time)
  obtain ⟨h₁,h₂⟩ := h hpL hL hn
  have h₃ : (w.len:ℝ) ≤ N+1 := by exact_mod_cast hw'
  have h₄ : (v.len:ℝ) ≤ w.len := by exact_mod_cast hv
  have h₅ := i.mpos
  refine ⟨L,v,((N:ℝ)+2)/i.m,hh,?_,?_,by positivity,?_,h₂⟩
  · linarith only [hL,mul_le_mul_of_nonneg_right hσ' hT.le]
  · exact (mul_le_mul_of_nonneg_right (by linarith only [h₃,h₄] : (v.len:ℝ) ≤ N+2)
      (Real.rpow_nonneg hpL.le _)).trans h₁
  · rw [le_div_iff₀ h₅]
    linarith only [h₃,hp']

end Switching.Two
