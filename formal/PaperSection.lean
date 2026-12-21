module
public import MCSSStatementBase

public import PaperSampleResults

@[expose] public section

/-! Recover the starting coordinates of the final three pieces,
keeping the first-order asymptotic of the available depth. -/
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

theorem SectionLaw.depth (hs : SectionLaw ξ) {e z : ℝ → ℝ}
    (hp : 0 < n) (he : ∀ᶠ L in 𝓝[>] 0, |e L| ≤ B*L^(n+1))
    (hz : Tendsto (fun L => z L/L^n) (𝓝[>] 0) (𝓝 a)) :
    ∃ w : ℝ → ℝ, Tendsto (fun L => w L/L^n) (𝓝[>] 0) (𝓝 (-a)) ∧
      ∀ᶠ L in 𝓝[>] 0, ξ (0,e L,-w L) = (0,e L,z L) := by
  obtain ⟨f,hf,h₀,hx⟩ := hs
  obtain ⟨K,S,hS,hK⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he
    simpa using (tendsto_const_nhds (x := B)).mul (ht.pow (n+1))
  let w := fun L => f (e L)-z L
  have hw : Tendsto (fun L => w L/L^n) (𝓝[>] 0) (𝓝 (-a)) := by
    apply Two.transfer_limit (M := K*B) hz.neg
    filter_upwards [small_pos,he,hu.eventually hS] with L hL h₁ h₂
    have h₃ : |f (e L)| ≤ (K:ℝ)*|e L| := by
      simpa [h₀] using hK.norm_sub_le h₂ (mem_of_mem_nhds hS)
    simp only [w,sub_div,sub_neg_eq_add,sub_add_cancel]
    rw [abs_div,abs_of_pos (pow_pos hL _),div_le_iff₀ (pow_pos hL _)]
    rw [pow_succ] at h₁
    exact h₃.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (K:ℝ))).trans
      (by apply le_of_eq; ring))
  have hw' : Tendsto (fun L => -w L) (𝓝[>] 0) (𝓝 0) := by
    have hh := (hw.mul (ht.pow n)).neg
    rw [zero_pow hp.ne',mul_zero,neg_zero] at hh
    exact hh.congr' (small_pos.mono fun L hL => by simp [hL.ne'])
  refine ⟨w,hw,?_⟩
  filter_upwards [(hu.prodMk_nhds hw').eventually hx] with L h
  change ξ (0,e L,-w L) = (0,e L,-w L+f (e L)) at h
  rw [h,show -w L+f (e L) = z L by dsimp [w]; ring]

theorem ClosingLaw.cap (hc : ClosingLaw F ξ) {e z : ℝ → ℝ}
    (hp : 5 < n) (he : ∀ᶠ L in 𝓝[>] 0, |e L| ≤ B*L^(n+1))
    (hz : Tendsto (fun L => z L/L^n) (𝓝[>] 0) (𝓝 a))
    (hr : 0 < r) (ha : r < a) (hδ : 0 < δ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ b ∈ euclidean (r*L^n),
      ∃ w : Trip F End (ξ (0,e L,-z L)) b, w.labels = [1,-1,1] ∧ w.time ≤ δ*L := by
  obtain ⟨d₀,hd,hd'⟩ := exists_between ha
  have hd₀ := hr.trans hd
  have hε := div_pos hr hd₀
  obtain ⟨Q,R,hQ,hR,hc'⟩ := hc (1-r/d₀)
    (sub_pos.mpr ((div_lt_one hd₀).mpr hd)) (sub_lt_self _ hε)
  rw [sub_sub_cancel] at hc'
  have hδ' := div_pos hδ hR
  filter_upwards [small_pos,he,hz.eventually_const_lt hd',hz.eventually_lt_const
    (show a < a+1 by linarith),small_pow (a+1) (pow_pos hδ' 5) hp,
    small_pow B (mul_pos hQ hd₀) (Nat.lt_succ_self n),
    small_uniform hc' (δ/R),small_mul (δ/R) one_pos]
    with L hL h₀ h₁ h₂ h₃ h₄ h₅ h₆ b hb
  have hL₀ := pow_pos hL n
  have hdL : d₀*L^n < z L := (lt_div_iff₀ hL₀).mp h₁
  obtain ⟨σ,hσ,hσ'⟩ := Closing.root5 ((mul_pos hd₀ hL₀).trans hdL)
  have hs : σ ≤ δ/R*L := by
    apply (pow_le_pow_iff_left₀ hσ.le (by positivity) (by decide : 5 ≠ 0)).mp
    rw [hσ',mul_pow]
    exact ((div_lt_iff₀ hL₀).mp h₂).le.trans h₃
  have hu : |e L| ≤ Q*σ^2 := by
    rw [mul_assoc] at h₄
    refine (h₀.trans h₄).trans (mul_le_mul_of_nonneg_left ?_ hQ.le)
    rw [← hσ'] at hdL
    exact hdL.le.trans (pow_le_pow_of_le_one hσ.le (hs.trans h₆.le) (by decide))
  have hb' : b ∈ euclidean (r/d₀*σ^5) := by
    refine lt_of_lt_of_le hb (pow_le_pow_left₀ (mul_pos hr hL₀).le ?_ 2)
    change r*L^n ≤ r/d₀*σ^5
    rw [hσ']
    simpa [← mul_assoc,hd₀.ne'] using mul_le_mul_of_nonneg_left hdL.le hε.le
  rw [← hσ']
  obtain ⟨w,hw,ht⟩ := h₅ σ hσ hs (e L) hu b hb'
  exact ⟨w,hw,ht.trans ((mul_le_mul_of_nonneg_left hs hR.le).trans
    (by rw [← mul_assoc,mul_div_cancel₀ _ hR.ne']))⟩

end Switching.Two.Paper
