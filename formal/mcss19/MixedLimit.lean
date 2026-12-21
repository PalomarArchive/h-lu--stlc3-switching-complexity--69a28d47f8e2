import ExtendedBudget

/-! The switch law for arbitrary budgets with values in ℕ ∪ {∞}.
They may alternate between finite and unrestricted along any sequence.
All times in the right-hand filter are strictly positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {F : Pair} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}

def scaledBudget (γ T : ℝ) (m : WithTop ℕ) : ℝ≥0∞ :=
  WithTop.recTopCoe ∞ (fun i : ℕ => ENNReal.ofReal ((i:ℝ)*T^γ)) m

@[simp] theorem scaled_nat (m : ℕ) :
    scaledBudget γ T (m:WithTop ℕ) = ENNReal.ofReal ((m:ℝ)*T^γ) := rfl
@[simp] theorem scaled_top : scaledBudget γ T ⊤ = ∞ := rfl

def limitProfile (R C : ℝ) (p : ℕ) (L : ℝ≥0∞) : ℝ :=
  if L = ∞ then R else radiusProfile R C p L.toReal

@[simp] theorem limitProfile_top (R C : ℝ) (p : ℕ) : limitProfile R C p ∞ = R := by
  simp [limitProfile]

@[simp] theorem limitProfile_zero (R C : ℝ) (p : ℕ) : limitProfile R C p 0 = 0 := by
  simp [limitProfile,radiusProfile]

theorem limitProfile_positive (R C : ℝ) (p : ℕ) (hx : 0 < x) :
    limitProfile R C p (ENNReal.ofReal x) = R*max 0 (1-(C/x)^p) := by
  rw [limitProfile,ite_eq_right ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hx.le,profile_pos_formula hx]

variable {L : ℝ≥0∞}

theorem scaled_finite (hl : L ≠ ∞)
    (hn : Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 L)) :
    ∃ m : ℝ → ℕ, (∀ᶠ T in 𝓝[>] 0, n T = (m T:WithTop ℕ)) ∧
      Tendsto (fun T => (m T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 L.toReal) := by
  let m := fun T => (n T).untopD 0
  have hm : ∀ᶠ T in 𝓝[>] 0, n T = (m T:WithTop ℕ) := by
    filter_upwards [hn.eventually_lt_const (lt_top_iff_ne_top.mpr hl)] with T hT
    unfold m
    generalize n T = u at hT ⊢
    induction u using WithTop.recTopCoe with
    | top => exact False.elim (lt_irrefl _ hT)
    | coe i => rfl
  refine ⟨m,hm,((ENNReal.tendsto_toReal hl).comp hn).congr' ?_⟩
  filter_upwards [hm,small_pos] with T ht hT
  rw [Function.comp_apply,ht,scaled_nat,ENNReal.toReal_ofReal]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hT _).le

theorem scaled_infinite
    (hn : Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 ∞)) :
    ∃ m : ℝ → ℕ, (∀ T, n T = (m T:WithTop ℕ) ∨ n T = ⊤) ∧
      Tendsto (fun T => (m T:ℝ)*T^γ) (𝓝[>] 0) atTop := by
  let m := fun T => (n T).untopD (Bands.budget γ T⁻¹ T)
  refine ⟨m,?_,Filter.tendsto_atTop.mpr ?_⟩
  · intro T
    unfold m
    generalize n T = u
    induction u using WithTop.recTopCoe with
    | top => exact Or.inr rfl
    | coe i => exact Or.inl rfl
  intro b
  filter_upwards [small_pos,hn.eventually_const_lt (ENNReal.ofReal_lt_top (r := b)),
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop b)] with T ht hu hv
  unfold m
  generalize n T = u at hu ⊢
  induction u using WithTop.recTopCoe with
  | top => exact hv.trans (Bands.bounds (inv_pos.mpr ht) ht γ).1
  | coe i =>
    by_contra! h
    exact hu.not_ge (ENNReal.ofReal_le_ofReal h.le)

theorem Law.mixed (h : Law V γ P p R C) (n : ℝ → WithTop ℕ) (L : ℝ≥0∞)
    (hn : Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun T => realRadius V T (n T)/T^P) (𝓝[>] 0) (𝓝 (limitProfile R C p L)) := by
  by_cases hl : L = ∞
  · subst L
    rw [limitProfile_top]
    obtain ⟨m,hm,ht⟩ := scaled_infinite hn
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (h.infinite m ht) ε hε,
      Metric.tendsto_nhds.mp h.unrestricted ε hε] with T hf hu
    rcases hm T with he|he
    · rw [he]
      exact hf
    rw [he]
    exact hu
  obtain ⟨m,hm,ht⟩ := scaled_finite hl hn
  rw [limitProfile,ite_eq_right hl]
  apply (h.finite _ m ht).congr'
  filter_upwards [hm] with T he
  rw [he]
  rfl

theorem Law.mixed_miss (h : Law V γ P p R C) (n : ℝ → WithTop ℕ) (L : ℝ≥0∞)
    (hl : L < ENNReal.ofReal C)
    (hn : Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 L)) :
    ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ allowed V T (n T) := by
  have he := (hl.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨m,hm,ht⟩ := scaled_finite he hn
  have hx : L.toReal < C := (ENNReal.ofReal_lt_ofReal_iff h.constants.2).mp
    (by rwa [ENNReal.ofReal_toReal he])
  filter_upwards [hm,h.miss _ hx m ht] with T hem hh
  rw [hem]
  exact hh

end Switching.Physical
