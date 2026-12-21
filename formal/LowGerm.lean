module
public import MCSSStatementBase

public import LowOrbit

@[expose] public section

/-! Right-hand comparison of analytic functions, with quantitative derivative control even when two germs agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {a b : ℝ → ℝ}

lemma negative_lead (ha : AnalyticAt ℝ a 0)
    (h : ¬ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ a x) :
    ∃ k : ℕ, ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 < 0 ∧ ∀ᶠ x in 𝓝 0, a x = x^k*b x := by
  obtain ⟨k,b,hb,hn,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (fun hz => h ((small hz).mono fun _ hh => hh.ge))
  simp only [sub_zero,smul_eq_mul] at he
  refine ⟨k,b,hb,?_,he⟩
  by_contra! hp
  have hb₀ : 0 < b 0 := lt_of_le_of_ne hp hn.symm
  apply h
  filter_upwards [pos_right,small he,small (hb.continuousAt.eventually
    (lt_mem_nhds hb₀))] with x hx hh ht
  rw [hh]
  exact (mul_pos (pow_pos hx _) ht).le

lemma germ_sign (ha : AnalyticAt ℝ a 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ a x) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), a x < 0) := by
  by_cases h : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ a x
  · exact Or.inl h
  obtain ⟨k,b,hb,h₀,he⟩ := negative_lead ha h
  right
  filter_upwards [pos_right,small he,small (hb.continuousAt.eventually
    (gt_mem_nhds h₀))] with x hx hh ht
  rw [hh]
  exact mul_neg_of_pos_of_neg (pow_pos hx _) ht

lemma germ_le (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (h : ∃ᶠ x in 𝓝[>] (0:ℝ), a x ≤ b x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), a x ≤ b x := by
  rcases germ_sign (hb.sub ha) with he|he
  · simpa only [Pi.sub_apply,sub_nonneg] using he
  obtain ⟨x,hx,hx'⟩ := (h.and_eventually he).exists
  exact False.elim ((sub_neg.mp hx').not_ge hx)

lemma germ_min {I : Type} [Finite I] [Nonempty I] {f : I → ℝ → ℝ}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ i, ∀ j, ∀ᶠ x in 𝓝[>] (0:ℝ), f i x ≤ f j x := by
  let := Fintype.ofFinite I
  have h : ∃ᶠ x in 𝓝[>] (0:ℝ), ∃ i, ∀ j, f i x ≤ f j x := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro x
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => f j x) Finset.univ_nonempty
    exact ⟨i,fun j => hi _ (Finset.mem_univ j)⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp h
  exact ⟨i,fun j => germ_le (hf _) (hf _) (hi.mono fun _ h' => h' j)⟩

lemma germ_max {I : Type} [Finite I] [Nonempty I] {f : I → ℝ → ℝ}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ i, ∀ j, ∀ᶠ x in 𝓝[>] (0:ℝ), f j x ≤ f i x := by
  obtain ⟨i,hi⟩ := germ_min (f := fun i => -f i) (fun i => (hf i).neg)
  exact ⟨i,fun j => by simpa using hi j⟩

lemma log_deriv (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0) :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ 0 < r 0 ∧
      ∀ᶠ x in 𝓝 0, x * deriv a x = a x * r x := by
  by_cases h : ∀ᶠ x in 𝓝 0, a x = 0
  · refine ⟨fun _ => 1,continuousAt_const,zero_lt_one,?_⟩
    have he : a =ᶠ[𝓝 0] fun _ => 0 := h
    filter_upwards [h,he.deriv] with x hx he'
    simp [hx,he']
  obtain ⟨n,b,hb,hb₀,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  simp only [sub_zero,smul_eq_mul] at he
  cases n with
  | zero => exact False.elim (hb₀ (by simpa [h₀] using he.self_of_nhds.symm))
  | succ n =>
    let r := fun x => (n:ℝ)+1 + x*deriv b x / b x
    refine ⟨r,continuousAt_const.add ((continuousAt_id.mul hb.deriv.continuousAt).div
      hb.continuousAt hb₀),by simp [r]; positivity,?_⟩
    have hh : a =ᶠ[𝓝 0] fun x => x^(n+1)*b x := he
    filter_upwards [hb.eventually_analyticAt,he,hh.deriv,
      hb.continuousAt.eventually_ne hb₀] with x hx he' hd hn
    rw [he',hd,((hasDerivAt_pow _ _).fun_mul hx.differentiableAt.hasDerivAt).deriv]
    simp only [r,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

lemma slope_dominates (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0)
    (hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ a x) (C : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C*a x ≤ deriv a x := by
  obtain ⟨r,hr,hp,he⟩ := log_deriv ha h₀
  have hc : ∀ᶠ x in 𝓝 (0:ℝ), x*C < r x :=
    (continuousAt_id.mul continuousAt_const).eventually_lt hr (by simpa using hp)
  filter_upwards [pos_right,hn,small he,small hc] with x hx h₁ h₂ h₃
  apply le_of_mul_le_mul_left _ hx
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃.le h₁]

lemma slope_control (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0)
    (hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ a x) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), x * |deriv a x| ≤ C * a x := by
  obtain ⟨r,hr,hp,he⟩ := log_deriv ha h₀
  refine ⟨|r 0|+1,by positivity,?_⟩
  filter_upwards [pos_right,hn,small he,small (hr.abs.eventually
    (gt_mem_nhds (lt_add_one |r 0|)))] with x hx h₁ h₂ h₃
  have he' := congrArg abs h₂
  rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg h₁] at he'
  rw [he',mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt h₃) h₁

end Switching.Low

