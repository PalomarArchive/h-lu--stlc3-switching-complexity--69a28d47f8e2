module
public import MCSS19
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Filter Metric MeasureTheory Switching
open scoped Topology Matrix.Norms.Operator Asymptotics ENNReal NNReal
namespace MCSSClaims
theorem thm_1_1_simple_theorem11 : Two.Theorem11 Two.Affine.fields ∧ Two.Theorem11 Two.Quadratic.fields := Switching.Two.Paper.simple_theorem11
theorem thm_1_1_theorem11 : Two.Theorem11 Two.Affine.fields ∧ Two.Theorem11 Two.Quadratic.fields := Switching.Two.Paper.theorem11
theorem thm_1_2_affine_complete : Physical.CompleteLaw Two.Affine.fields 2 9 3 (123196597 / 11287019520) ((105815808 / 3079914925) ^ ((1 : ℝ) / 2))
  ∧ Physical.CompleteLaw (Physical.blend Two.Affine.fields) (1 / 2) 9 5 (123196597 / 11287019520) ((1170450000 / 295795029397) ^ ((1 : ℝ) / 4)) := Switching.Physical.affine_complete
theorem thm_1_2_quadratic_complete : Physical.CompleteLaw Two.Quadratic.fields 2 9 3 (7 / (9 * 2 ^ 29)) (9216 * √35 / 175) ∧ Physical.CompleteLaw
  (Physical.blend Two.Quadratic.fields) (1 / 2) 9 5 (7 / (9 * 2 ^ 29)) (20 * √7 / 49) := Switching.Physical.quadratic_complete
theorem lem_2_1_affine_coarse : ∀ (i : Two.Kind), Two.Reduction.EffectiveCoarse (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) (3 /
  2) i := Switching.Two.Reduction.affine_coarse
theorem lem_2_1_quadratic_coarse : ∀ (i : Two.Kind), Two.Reduction.EffectiveCoarse (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 1 i := Switching.Two.Reduction.quadratic_coarse
theorem lem_2_2_affine_close : Two.Paper.Lemma22 Two.Affine.fields Two.Affine.Flow.back := Switching.Two.Paper.affine_close
theorem lem_2_2_quadratic_close : Two.Paper.Lemma22 Two.Quadratic.fields Two.Paper.Quad.shift.back := Switching.Two.Paper.quadratic_close
theorem lem_4_1_affine_moments : Two.Paper.Moments41 (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (2 / 3) ∧ Two.Paper.Local42
  (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (3 / 2) (2 / 3) (-17 / 3) (3 / 2) := Switching.Two.Paper.affine_moments
theorem lem_4_1_quadratic_moments : Two.Paper.Moments41 (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 (1 / 2) ∧ Two.Paper.Local42
  (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 1 (1 / 2) (1 / 8) 1 := Switching.Two.Paper.quadratic_moments
theorem lem_4_1_affine : Two.Reduction.FromPhysical Two.Affine.fields (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (3 / 2) (2 /
  3) (-17 / 3) (3 / 2) := Switching.Two.Reduction.affine
theorem lem_4_1_quadratic : Two.Reduction.FromPhysical Two.Quadratic.fields (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 1 (1 / 2)
  (1 / 8) 1 := Switching.Two.Reduction.quadratic
theorem lem_4_2_of_budget : ∀ {G : Two.Pair} {k : ℕ} {i : Two.Kind} {c ν ν₁ β a : ℝ} {S : Two.NegativeWords G i} {N : ℕ → ℕ} {T E : ℕ → ℝ},
  Two.Paper.Local42 G k c ν ν₁ β → 4 ≤ k → Two.Paper.FiniteScale S k N T → S.ScalarEnergy β E → Filter.Tendsto (fun n => ∫ (t : ℝ) in 0..1, |S.X n
  t| ^ i.α) Filter.atTop (nhds a) → Two.Paper.price c ν ν₁ β i * a ^ i.j ≤ Filter.liminf (S.cost E) Filter.atTop := Switching.Two.Paper.Local42.of_budget
theorem lem_4_2_from_low : ∀ {F M : Two.Pair} {φ ξ : State → State} {ω : State → ℝ} {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {i : Two.Kind} {c ν ν₁ β
  d a B : ℝ}, Two.Paper.Normal F M φ ξ ω g H → Two.Paper.Data g H ψ k c ν ν₁ β d → ∀ (J₀ : Two.Shape (Two.Paper.centered M ψ) k) {S :
  Two.NegativeWords (Two.Paper.centered M ψ) i} {E₀ : ℕ → ℝ}, Filter.Tendsto (fun n => ∫ (t : ℝ) in 0..1, |S.X n t| ^ i.α) Filter.atTop (nhds a) →
  (∀ᶠ (n : ℕ) in Filter.atTop, S.countScale k n ≤ B) → S.ScalarEnergy β E₀ → Two.Paper.price c ν ν₁ β i * a ^ i.j ≤ Filter.liminf (S.cost E₀)
  Filter.atTop := Switching.Two.Paper.Selection.from_low
theorem lem_4_2_any_cuts : ∀ {F : Two.Pair} {k : ℕ} {β ν c ν₁ : ℝ} (J : Two.Shape F k), Two.Paper.Moments41 F k ν ∧ Two.Paper.Local42 F k c ν ν₁ β
  → Two.Reduction.AnyCuts F k c ν ν₁ β := Switching.Two.Reduction.any_cuts
theorem cor_6_1_family_complete : ∀ (k : ℕ), 4 ≤ k → Physical.CompleteLaw (Two.Family.fields k) (↑k - 2) (2 * k + 1) 3 (Two.Family.radiusConstant
  k) (Two.Family.switchConstant k Two.Kind.ends (1 / 12)) ∧ Physical.CompleteLaw (Physical.blend (Two.Family.fields k)) ((↑k - 3) / 2) (2 * k + 1)
  5 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.interval (1 / 2880)) := Switching.Physical.family_complete
theorem cor_6_1_family : ∀ (k : ℕ), 4 ≤ k → Two.Reduction.FromPhysical (Two.Family.fields k) (Two.Paper.centered (Two.Family.fields k)
  Two.Paper.Poly.ψ) k 1 (1 / 2) (1 / 2) 1 := Switching.Two.Reduction.family
theorem cor_6_1_arbitrarily_high : ∀ (x : ℝ), ∃ k : ℕ, 4 ≤ k ∧ x < ↑k - 2 ∧ x < (↑k - 3) / 2 ∧ Physical.CompleteLaw (Two.Family.fields k) (↑k - 2)
  (2 * k + 1) 3 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.ends (1 / 12)) ∧ Physical.CompleteLaw (Physical.blend
  (Two.Family.fields k)) ((↑k - 3) / 2) (2 * k + 1) 5 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.interval (1 / 2880)) := Switching.Physical.arbitrarily_high
theorem prop_C_1_proposition_C1 : ∀ {ι : Type} [inst : Fintype ι] {E : Type} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → (∀ (T :
  ℝ), 0 < T → 0 ∈ interior (Low.all F T)) → ∀ (T : ℝ), 0 < T → 0 ∈ interior (Low.reachable F T (max 5 (Fintype.card ι))) := Switching.Low.proposition_C1
theorem prop_C_1_C1_lists : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : Fintype ι] [FiniteDimensional ℝ E]
  [inst_4 : DecidableEq ι], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → (∀ T > 0,
  0 ∈ interior (⋃ N, Low.reach F T N)) → ∀ T > 0, ∃ r > 0, ∀ x ∈ Metric.ball 0 r, ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧
  Physical.changes w ≤ max 5 (Fintype.card ι) - 1 ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path F w 0 x := Switching.Low.C1_lists
theorem prop_C_1_C1_return : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {T : ℝ} [inst_2 : Fintype ι]
  [FiniteDimensional ℝ E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → Low.STLC F
  → 0 < T → ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path F w
  0 0 := Switching.Low.C1_return
theorem prop_C_1_C1_germ_lists : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {V : Low.Fields ι E} {T : ℝ} [Finite ι]
  [inst_3 : DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → Low.Regular V → Low.Punctured
  V → 0 < T → ∃ r > 0, ∀ x ∈ Metric.ball 0 r, ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Set.range (Low.germs V)).ncard ∧ Physical.changes w ≤ max 5
  (Set.range (Low.germs V)).ncard - 1 ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path V w 0 x := Switching.Low.C1_germ_lists
end MCSSClaims
