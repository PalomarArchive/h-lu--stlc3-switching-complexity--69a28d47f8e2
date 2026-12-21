module
public import MCSSStatementBase

public import KawskiYoung
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Control the variation of x₂ on a sign interval by testing
on the rising and falling halves of a tent. No derivative at a corner is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

structure Front (T : ℝ) (x y z w : ℝ → ℝ) : Prop where
  cy : ContinuousOn y (Icc 0 T)
  cz : ContinuousOn z (Icc 0 T)
  cw : ContinuousOn w (Icc 0 T)
  dy : ∀ t ∈ Ioo 0 T, HasDerivAt y (x t) t
  dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (x t^3) t
  dw : ∀ t ∈ Ioo 0 T, ∃ B, HasDerivAt w B t ∧ z t^2 ≤ B

theorem Front.mono (H : Front T x y z w) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    w a ≤ w b := by
  refine increasing hab (H.cw.mono (Icc_subset_Icc ha hb)) ?_
  intro t ht
  obtain ⟨B,hd,hB⟩ := H.dw t (Ioo_subset_Ioo ha hb ht)
  exact ⟨_,hd,(sq_nonneg _).trans hB⟩

def test (l e σ : ℝ) (y z w D : ℝ → ℝ) (t : ℝ) :=
  w t + l^6*t + (8*l^6*e)*Real.sqrt (D t) + 2*l^3*(D t*z t)*σ - 6*l^5*σ*y t

lemma Front.half (H : Front T x y z w) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hl : 0 < l) (hσ : σ^2 = 1) (hs : ∀ t ∈ Ioo a b, 0 ≤ σ*x t)
    (D : ℝ → ℝ) (hd : Continuous D) (he : e^2 = 1)
    (hD : ∀ t ∈ Ioo a b, 0 < D t ∧ HasDerivAt D e t) :
    test l e σ y z w D a ≤ test l e σ y z w D b := by
  have hy := H.cy.mono (Icc_subset_Icc ha hb)
  have hz := H.cz.mono (Icc_subset_Icc ha hb)
  have hw := H.cw.mono (Icc_subset_Icc ha hb)
  refine increasing hab (by unfold test; fun_prop) ?_
  intro t ht
  have h := Ioo_subset_Ioo ha hb ht
  obtain ⟨B,hw',hB⟩ := H.dw t h
  obtain ⟨hp,hf⟩ := hD t ht
  have hw'' := hw'.fun_add ((hasDerivAt_id' t).const_mul (l^6))
  have hg := hw''.fun_add ((hf.sqrt hp.ne').const_mul (8*l^6*e))
  have hr := (((hf.fun_mul (H.dz t h)).const_mul (2*l^3)).mul_const σ)
  refine ⟨_,(hg.fun_add hr).fun_sub ((H.dy t h).const_mul (6*l^5*σ)),?_⟩
  simpa only [mul_one] using young hp hl hσ he (hs t ht) hB

lemma Front.sign (H : Front T x y z w) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hT : T ≤ 1) (hl : 0 < l) (hw : w T-w 0 ≤ l^6)
    (hσ : σ^2 = 1) (hs : ∀ t ∈ Ioo a b, 0 ≤ σ*x t) :
    |y b-y a| ≤ 3*l := by
  let m := (a+b)/2
  have hm : a ≤ m := by unfold m; linarith
  have hm' : m ≤ b := by unfold m; linarith
  have h₁ := H.half ha hm (hm'.trans hb) hl hσ
    (fun t ht => hs t (Ioo_subset_Ioo le_rfl hm' ht))
    (fun t => t-a) (by fun_prop) (show (1:ℝ)^2 = 1 by norm_num)
    fun t ht => ⟨sub_pos.mpr ht.1,(hasDerivAt_id' t).sub_const a⟩
  have h₂ := H.half (ha.trans hm) hm' hb hl hσ
    (fun t ht => hs t (Ioo_subset_Ioo hm le_rfl ht))
    (fun t => b-t) (by fun_prop) (show (-1:ℝ)^2 = 1 by norm_num)
    fun t ht => ⟨sub_pos.mpr ht.2,(hasDerivAt_id' t).const_sub b⟩
  simp only [test,sub_self,Real.sqrt_zero,mul_zero,zero_mul,
    show b-m = m-a by unfold m; ring] at h₁ h₂
  have hw' : w b-w a ≤ l^6 := by
    linarith only [H.mono le_rfl ha (hab.trans hb),H.mono (ha.trans hab) hb le_rfl,hw]
  have hm₁ : Real.sqrt (m-a) ≤ 1 :=
    (Real.sqrt_le_one).mpr (by linarith only [hm',ha,hb,hT])
  have hr : σ*(y b-y a) ≤ 3*l := by
    apply le_of_mul_le_mul_left _ (show 0 < 6*l^5 by positivity)
    linarith only [h₁,h₂,hw',mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ l^6 by positivity),
      mul_le_mul_of_nonneg_left (show b-a ≤ 1 by linarith) (show 0 ≤ l^6 by positivity)]
  have hy : σ*y a ≤ σ*y b := increasing (f := fun t => σ*y t) hab
    (continuousOn_const.mul (H.cy.mono (Icc_subset_Icc ha hb))) fun t ht =>
      ⟨_,(H.dy _ (Ioo_subset_Ioo ha hb ht)).const_mul σ,hs t ht⟩
  have he : |σ| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,hσ,Real.sqrt_one]
  rw [← one_mul |y b-y a|,← he,← abs_mul,mul_sub,abs_of_nonneg (sub_nonneg.mpr hy)]
  rwa [← mul_sub]

end Switching.Access.Kawski
