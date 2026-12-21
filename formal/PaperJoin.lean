module
public import MCSSStatementBase

public import PaperArc

@[expose] public section

/-! Exact joining of the two reference arcs. Strict monotonicity
gives uniqueness, and equality of the heights gives a quantitative
bound on the distance of the join from L/2. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
variable {v X Y : ℝ → ℝ} {r K L s t : ℝ}


structure Join (X ψ : ℝ → ℝ) (L s : ℝ) : Prop where
  inside : s ∈ Ioo 0 L
  match_height : ψ (X s) = ψ (X (s-L))
  only : ∀ t ∈ Icc 0 L, ψ (X t) = ψ (X (t-L)) → t = s
  jump : X (s-L) < 0 ∧ 0 < X s

namespace Reference
variable (R : Reference X g ψ c ν r K)
include R

theorem increasing : StrictMonoOn (ψ ∘ X) (Icc 0 r) := by
  intro x hx y hy h
  have he (t : ℝ) (ht : t ∈ Icc x y) : |t| ≤ r := by
    rw [abs_of_nonneg (hx.1.trans ht.1)]
    exact ht.2.trans hy.2
  obtain ⟨z,hz,hz'⟩ := mvt h (fun t ht => (R.dy t (he _ ht)).continuousAt.continuousWithinAt)
    (fun t ht => R.dy t (he _ (Ioo_subset_Icc_self ht)))
  have hp := (R.right z (he _ (Ioo_subset_Icc_self hz)) (hx.1.trans_lt hz.1)).2
  exact sub_pos.mp (hz'.symm ▸ mul_pos hp (sub_pos.mpr h))

theorem decreasing : StrictAntiOn (ψ ∘ X) (Icc (-r) 0) := by
  intro x hx y hy h
  have he (t : ℝ) (ht : t ∈ Icc x y) : |t| ≤ r := by
    rw [abs_of_nonpos (ht.2.trans hy.2)]
    linarith [hx.1,ht.1]
  obtain ⟨z,hz,hz'⟩ := mvt h (fun t ht => (R.dy t (he _ ht)).continuousAt.continuousWithinAt)
    (fun t ht => R.dy t (he _ (Ioo_subset_Icc_self ht)))
  have hp := (R.left z (he _ (Ioo_subset_Icc_self hz)) (hz.2.trans_le hy.2)).2
  exact sub_neg.mp (hz'.symm ▸ mul_neg_of_neg_of_pos hp (sub_pos.mpr h))

theorem join (hL : 0 < L) (hl : L ≤ r) : ∃ s, Join X ψ L s := by
  let F := fun t => ψ (X t)-ψ (X (t-L))
  have ht (t : ℝ) (h : t ∈ Icc 0 L) : t ∈ Icc 0 r := ⟨h.1,h.2.trans hl⟩
  have hs (t : ℝ) (h : t ∈ Icc 0 L) : t-L ∈ Icc (-r) 0 :=
    ⟨by linarith [h.1],sub_nonpos.mpr h.2⟩
  have hr := hL.trans_le hl
  have h₁ : ContinuousOn (ψ ∘ X) (Icc (-r) r) :=
    fun _ h => (R.dy _ (abs_le.mpr h)).continuousAt.continuousWithinAt
  have hc : ContinuousOn F (Icc 0 L) :=
    (h₁.mono (show Icc 0 L ⊆ Icc (-r) r from fun _ h => ⟨by linarith [h.1],h.2.trans hl⟩)).sub
      (h₁.comp (f := fun t => t-L) (by fun_prop) (fun t h => ⟨(hs t h).1,(hs t h).2.trans hr.le⟩))
  have hm : StrictMonoOn F (Icc 0 L) := by
    intro x hx y hy h
    apply sub_lt_sub (R.increasing (ht x hx) (ht y hy) h)
    exact R.decreasing (hs x hx) (hs y hy) (by linarith)
  have h₀ : F 0 < 0 := sub_neg.mpr (R.decreasing (hs 0 ⟨le_rfl,hL.le⟩)
    ⟨by linarith,le_rfl⟩ (by linarith))
  have h₂ : 0 < F L := by
    unfold F
    rw [sub_self]
    exact sub_pos.mpr (R.increasing ⟨le_rfl,hr.le⟩ ⟨hL.le,hl⟩ hL)
  obtain ⟨s,h₃,h₄⟩ := intermediate_value_Icc hL.le hc (show (0:ℝ) ∈ Icc (F 0) (F L)
    from ⟨h₀.le,h₂.le⟩)
  have ha : 0 < s := h₃.1.lt_of_ne (fun h => h₀.ne (h ▸ h₄))
  have hb : s < L := h₃.2.lt_of_ne (fun h => h₂.ne' (h ▸ h₄))
  refine ⟨s,⟨ha,hb⟩,sub_eq_zero.mp h₄,?_,?_,?_⟩
  · intro t ht' he
    exact hm.injOn ht' h₃ (show F t = F s by rw [h₄]; exact sub_eq_zero.mpr he)
  · exact (R.left _ (abs_le.mpr ⟨(hs s h₃).1,(hs s h₃).2.trans hr.le⟩)
      (sub_neg.mpr hb)).1
  exact (R.right _ (by rw [abs_of_pos ha]; exact hb.le.trans hl) ha).1
end Reference


theorem Reference.midpoint (R : Reference X g ψ c ν r K) (hL : 0 < L) (hl : L ≤ r)
    (h : Join X ψ L s) : |s-L/2| ≤ K/(c*ν^2)*L^2 := by
  obtain ⟨hs,hs'⟩ := h.inside
  have h₁ : |s| ≤ L := (abs_of_pos hs).le.trans hs'.le
  have h₂ : |s-L| ≤ L := by rw [abs_of_neg (sub_neg.mpr hs')]; linarith
  have hk := R.cost
  have hc := R.leading
  have hv := R.active.1
  have ha := (R.height s (h₁.trans hl)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ 3) hk.le)
  have hb := (R.height (s-L) (h₂.trans hl)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₂ 3) hk.le)
  rw [← h.match_height] at hb
  have hm : |c*ν^2*s^2-c*ν^2*(s-L)^2| ≤ 2*K*L^3 := by
    refine (abs_sub_le _ (ψ (X s)) _).trans ?_
    rw [abs_sub_comm (c*ν^2*s^2)]
    linarith only [ha,hb]
  rw [show c*ν^2*s^2-c*ν^2*(s-L)^2 = (2*L*(c*ν^2))*(s-L/2) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < 2*L*(c*ν^2))] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L*(c*ν^2))
  exact hm.trans_eq (by field_simp)

end Switching.Two.Paper
