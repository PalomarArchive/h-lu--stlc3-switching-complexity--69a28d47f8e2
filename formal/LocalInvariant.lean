module
public import MCSSStatementBase

public import AccessibleStep

@[expose] public section

/-! STLC excludes an invariant proper germ. The estimate on each
arc is applied inside one common neighborhood, independently of the number of pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

variable {C : ℝ}

def Estimate (V : Fields ι E) (G : E → E) (C : ℝ) (x : E) : Prop :=
  DifferentiableAt ℝ G x ∧ ∀ i, ‖fderiv ℝ G x (V i x)‖ ≤ C*‖G x‖

lemma invariant_arc {i : ι} (s : Arc (V i) x q) (hx : G x = 0)
    (hC : 0 < C) (ht : C*s.h < 1)
    (h : ∀ t ∈ Icc 0 s.h, Estimate V G C (s.g t)) : G q = 0 := by
  have hd (u) (hu : u ∈ Icc 0 s.h) :
      HasDerivWithinAt (G ∘ s.g) (fderiv ℝ G (s.g u) (V i (s.g u))) (Icc 0 s.h) u :=
    (h u hu).1.hasFDerivAt.comp_hasDerivWithinAt u (s.ode u hu)
  have hc : ContinuousOn (G ∘ s.g) (Icc 0 s.h) := fun t he => (hd _ he).continuousWithinAt
  obtain ⟨t,hm,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.pos.le) hc.norm
  have hh (u) (hu : u ∈ Ico 0 s.h) :
      ‖fderiv ℝ G (s.g u) (V i (s.g u))‖ ≤ C*‖G (s.g t)‖ :=
    ((h _ (Ico_subset_Icc_self hu)).2 i).trans
      (mul_le_mul_of_nonneg_left (hb (Ico_subset_Icc_self hu)) hC.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hh t hm
  simp only [Function.comp_apply,s.start,hx,sub_zero] at he
  have hp : ‖G (s.g t)‖ ≤ 0 := by
    by_contra! hn
    have hu := (mul_le_mul_of_nonneg_left hm.2 hC.le).trans_lt ht
    linarith only [he,mul_lt_mul_of_pos_right hu hn]
  have hq : ‖G (s.g s.h)‖ ≤ 0 := (hb (right_mem_Icc.mpr s.pos.le)).trans hp
  rw [s.finish] at hq
  exact norm_eq_zero.mp (le_antisymm hq (norm_nonneg _))

lemma invariant_trip (w : Trip V x q) (hx : G x = 0) (hC : 0 < C)
    (ht : C*w.time < 1) (h : w.On (Estimate V G C)) : G q = 0 := by
  induction w with
  | nil => exact hx
  | cons i s w ih =>
    rw [Trip.time,mul_add] at ht
    exact ih (invariant_arc s hx hC (by linarith [mul_nonneg hC.le w.nonneg]) h.1)
      (by linarith [mul_pos hC s.pos]) h.2

theorem conserved [Finite ι] (hV : Regular V) (hs : STLC V) (hg : G 0 = 0)
    (hC : 0 < C) (h : ∀ᶠ x in 𝓝 0, Estimate V G C x) : ∀ᶠ x in 𝓝 0, G x = 0 := by
  obtain ⟨t,ht,hl,hh⟩ := tiny ((hV.locality h).and
    (small ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show C*(0:ℝ) < 1 by simp)))))
  filter_upwards [mem_interior_iff_mem_nhds.mp (hs t ht)] with q hq
  obtain ⟨w,_,hw⟩ := hq
  exact invariant_trip w hg hC ((mul_lt_mul_of_pos_left hw hC).trans hh) (hl _ w hw)

end Switching.Access
