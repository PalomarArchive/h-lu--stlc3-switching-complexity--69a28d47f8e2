module
public import MCSSStatementBase

public import LowInsertion

@[expose] public section

/-! Extremal graphs and the tangent inequalities for fields with nonzero initial velocity. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a d : ℝ → ℝ} {k : ℕ} {c : ℝ}

lemma Flat.sub (ha : Flat a) (hd : Flat d) : Flat (a-d) := by
  refine ⟨ha.reg.sub hd.reg,by simp [ha.zero,hd.zero],?_⟩
  rw [(ha.reg.differentiableAt.hasDerivAt.sub hd.reg.differentiableAt.hasDerivAt).deriv,
    ha.slope,hd.slope,sub_zero]

lemma Orbit.out_support {g : ℝ → ℝ} (hg : Orbit f g) (hf : AnalyticAt ℝ f 0)
    (hi : Out f) (ha : Flat a) (he : ∀ᶠ x in 𝓝[>] (0:ℝ), a x ≤ g x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ residual f a x := by
  obtain ⟨K,hK,hl⟩ := ha.close hg.toFlat hf
  let p := (f 0).1/2
  have hp : 0 < p := half_pos hi.1
  have h₁ : ∀ᶠ x in 𝓝 0, p < (f (x,g x)).1 :=
    (hg.lim.eventually (hf.continuousAt.fst.eventually
      (lt_mem_nhds (half_lt_self hi.1))))
  have h₂ := slope_dominates (hg.toFlat.sub ha).reg (hg.toFlat.sub ha).zero
    (he.mono fun _ h => sub_nonneg.mpr h) (K/p)
  have h₃ : ∀ᶠ x in 𝓝 0, deriv (g-a) x = deriv g x-deriv a x := by
    filter_upwards [ha.reg.eventually_analyticAt,hg.reg.eventually_analyticAt] with x hx hy
    exact (hy.differentiableAt.hasDerivAt.sub hx.differentiableAt.hasDerivAt).deriv
  filter_upwards [small hl,he,small h₁,h₂,small hg.equation,small h₃] with x hx ht h₄ h₅ h₆ h₇
  rw [h₇,Pi.sub_apply,div_mul_eq_mul_div] at h₅
  have h₈ := (div_le_iff₀ hp).mp h₅
  have h₉ : 0 ≤ deriv g x - deriv a x :=
    (div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr ht)) hp.le).trans h₅
  rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hx
  unfold rate at hx
  unfold residual at h₆ ⊢
  linarith only [h₆,h₈,(abs_le.mp hx).1,mul_le_mul_of_nonneg_right h₄.le h₉]

lemma Orbit.in_support {g : ℝ → ℝ} (hg : Orbit f g) (hf : AnalyticAt ℝ f 0)
    (hi : Inward f) (ha : Flat a) (he : ∀ᶠ x in 𝓝[>] (0:ℝ), g x ≤ a x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ residual f a x := by
  obtain ⟨K,hK,hl⟩ := ha.close hg.toFlat hf
  let p := -(f 0).1/2
  have hp : 0 < p := half_pos (neg_pos.mpr hi.1)
  have h₁ : ∀ᶠ x in 𝓝 0, p < -(f (x,g x)).1 :=
    (hg.lim.eventually (hf.continuousAt.fst.neg.eventually
      (lt_mem_nhds (half_lt_self (neg_pos.mpr hi.1)))))
  have h₂ := slope_dominates (ha.sub hg.toFlat).reg (ha.sub hg.toFlat).zero
    (he.mono fun _ h => sub_nonneg.mpr h) (K/p)
  have h₃ : ∀ᶠ x in 𝓝 0, deriv (a-g) x = deriv a x-deriv g x := by
    filter_upwards [ha.reg.eventually_analyticAt,hg.reg.eventually_analyticAt] with x hx hy
    exact (hx.differentiableAt.hasDerivAt.sub hy.differentiableAt.hasDerivAt).deriv
  filter_upwards [small hl,he,small h₁,h₂,small hg.equation,small h₃] with x hx ht h₄ h₅ h₆ h₇
  rw [h₇,Pi.sub_apply,div_mul_eq_mul_div] at h₅
  have h₈ := (div_le_iff₀ hp).mp h₅
  have h₉ : 0 ≤ deriv a x - deriv g x :=
    (div_nonneg (mul_nonneg hK.le (sub_nonneg.mpr ht)) hp.le).trans h₅
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hx
  unfold rate at hx
  unfold residual at h₆ ⊢
  linarith only [h₆,h₈,(abs_le.mp hx).1,mul_le_mul_of_nonneg_right h₄.le h₉]

lemma Flat.vertical (ha : Flat a) (hf : AnalyticAt ℝ f 0) (hy : 0 < (f 0).2) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ residual f a x := by
  have h₀ : 0 < residual f a 0 := by
    rw [residual,ha.zero,ha.slope,mul_zero,sub_zero]
    exact hy
  exact small (((residual_reg hf ha).continuousAt.eventually (lt_mem_nhds h₀)).mono
    fun _ h => le_of_lt h)

structure Side (V : Fields ι Plane) (a d : ℝ → ℝ) : Prop where
  left : Flat a
  right : Flat d
  gap : ∀ᶠ x in 𝓝[>] (0:ℝ), d x ≤ a x
  active : ∀ i, V i 0 ≠ 0 → ∀ᶠ x in 𝓝[>] (0:ℝ),
    0 ≤ residual (V i) a x ∧ 0 ≤ residual (V i) d x
  still : ∀ i, V i 0 = 0 → ∃ H > (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ),
    -H*(a x-d x) ≤ residual (V i) a x

theorem select_side [Finite ι] (hV : Regular V) (hv : Axis V)
    (hn : ∀ l, 0 ≤ (V l 0).2)
    (hg : ∀ {i j : ι} {a d : ℝ → ℝ}, Out (V i) → Orbit (V i) a →
      Inward (V j) → Orbit (V j) d → ∀ᶠ x in 𝓝[>] (0:ℝ), d x ≤ a x)
    (hs : ∀ {i j l : ι} {a d : ℝ → ℝ}, Out (V i) → Orbit (V i) a →
      Inward (V j) → Orbit (V j) d → AnalyticAt ℝ (V l) 0 → V l 0 = 0 →
      ∃ H > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), -H*(a u-d u) ≤ residual (V l) a u) :
    ∃ a d, Side V a d := by
  let I := {i // Out (V i)}
  let J := {j // Inward (V j)}
  have : Nonempty I := nonempty_subtype.mpr hv.1
  have : Nonempty J := nonempty_subtype.mpr hv.2
  choose A hA using fun i : I => orbit_exists (hV i.val) i.property.along
  choose D hD using fun j : J => orbit_exists (hV j.val) j.property.along
  obtain ⟨i,hi⟩ := germ_min (f := A) (fun i => (hA i).reg)
  obtain ⟨j,hj⟩ := germ_max (f := D) (fun j => (hD j).reg)
  have hgap := hg i.property (hA i) j.property (hD j)
  refine ⟨A i,D j,(hA i).toFlat,(hD j).toFlat,hgap,?_,?_⟩
  · intro l hl
    rcases (hn l).eq_or_lt with he|he
    · rcases lt_trichotomy (V l 0).1 0 with h₁|h₁|h₁
      · let k : J := ⟨l,h₁,he.symm⟩
        have hh := (hj k).and hgap
        exact ((hD k).in_support (hV l) k.property (hA i).toFlat
          (hh.mono fun _ h' => h'.1.trans h'.2)).and
            ((hD k).in_support (hV l) k.property (hD j).toFlat (hj k))
      · exact False.elim (hl (Prod.ext h₁ he.symm))
      · let k : I := ⟨l,h₁,he.symm⟩
        have hh := hgap.and (hi k)
        exact ((hA k).out_support (hV l) k.property (hA i).toFlat (hi k)).and
          ((hA k).out_support (hV l) k.property (hD j).toFlat
            (hh.mono fun _ h' => h'.1.trans h'.2))
    exact ((hA i).toFlat.vertical (hV l) he).and ((hD j).toFlat.vertical (hV l) he)
  · exact fun l hl => hs i.property (hA i) j.property (hD j) (hV l) hl

theorem Missing.side [Finite ι] (h : Missing V T) (hT : 0 < T) (hV : Regular V)
    (hv : Axis V) : ∃ a d, Side V a d := by
  exact select_side hV hv (h.nonneg hT hV hv) (h.gap hT) (h.stationary hT)

end Switching.Low

