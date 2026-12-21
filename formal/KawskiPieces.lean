module
public import MCSSStatementBase

public import KawskiLinear
public import KawskiInput

@[expose] public section

/-! Linear primitives on finite controlled paths. The sign bound
uses the actual number of positive-duration pieces, including repeated labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

variable {j : Physical.Weight} {p q : Four} {n : ℕ}

lemma first_linear (l : Low.Arc (Relax.mix (pair A) j) p q)
    (ht : t ∈ Icc 0 l.h) : (l.g t).1 = p.1+((2*j.val-1)*A)*t := by
  let L := ContinuousLinearMap.fst ℝ ℝ State
  have h := arc_driven (pair_cont A) j l
  have h₁ := h.integral 0 t le_rfl ht.1 ht.2
  have hi := vel_integrable (pair_cont A) ht.1 h.meas h.range
    (h.run.cont.mono (Icc_subset_Icc le_rfl ht.2))
  have he := congrArg L h₁
  rw [← L.intervalIntegral_comp_comm hi,map_sub,l.start] at he
  have hf (r : ℝ) :
      L (Relax.velocity (pair A) (fun _ => j.val) l.g r) = (2*j.val-1)*A := by
    rw [Relax.velocity,velocity_eq]
    rfl
  simp_rw [hf,intervalIntegral.integral_const,smul_eq_mul] at he
  change (l.g t).1-p.1 = (t-0)*_ at he
  linarith

theorem controlled (m : Trip (Relax.mix (pair A)) p q) :
    ∃ u f, Driven (pair A) m.time u f ∧ f 0 = p ∧ f m.time = q ∧
      Limited (fun t => (f t).1) m.time m.len := by
  induction m with
  | nil a =>
    obtain ⟨u,f,h,h₀,he⟩ := trip_driven (pair_cont A) (.nil a)
    refine ⟨u,f,h,h₀,he,?_⟩
    intro b hb σ _ ha
    obtain ⟨r,hr,_⟩ := ha.initial
    exact hr.2.not_ge (hb.trans hr.1.le)
  | cons i l m ih =>
    obtain ⟨u,f,h,h₀,he,hf⟩ := ih
    have hh := l.finish.trans h₀.symm
    refine ⟨_,_,(arc_driven (pair_cont A) i l).join (pair_cont A) h hh,
      (paste_left _ _ l.pos.le).trans l.start,
      (paste_right hh (le_add_of_nonneg_right m.nonneg)).trans
        (by rw [add_sub_cancel_left,he]),?_⟩
    refine hf.join m.nonneg (d := l.h) (u := (l.g 0).1) (v := (2*i.val-1)*A) ?_ ?_
    · intro r hr
      rw [paste_left _ _ hr.2,l.start]
      exact first_linear l hr
    intro r hr
    rw [paste_right hh hr.1]

lemma driven_input {u : ℝ → ℝ} {f : ℝ → Four} (ha : 0 < A)
    (h : Driven (pair A) T u f) (h₀ : f 0 = 0) :
    Input A T (fun t => (2*u t-1)*A) f := by
  refine ⟨(((measurable_const.mul h.meas).sub measurable_const).mul_const _).aemeasurable,
    Filter.Eventually.of_forall ?_,h.run.cont,h₀,?_⟩
  · intro t
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_left ha.le (abs_le.mpr
      ⟨by linarith [(h.range t).1],by linarith [(h.range t).2]⟩)
  intro a b hab hb ht
  rw [h.integral _ _ hab hb ht]
  exact intervalIntegral.integral_congr fun r _ => velocity_eq _ _ _

theorem piece_bound (ha : 0 < A) (m : Trip (Relax.mix (pair A)) 0 q) (hn : m.len ≤ n) :
    ∃ p f, Input A m.time p f ∧ f m.time = q ∧ AtMost (fun t => (f t).1) 0 m.time n := by
  obtain ⟨u,f,h,h₀,he,hf⟩ := controlled m
  refine ⟨_,_,driven_input ha h h₀,he,?_⟩
  intro σ _ hσ
  exact hf 0 le_rfl σ (by simp [h₀]) (hσ.weaken (by omega))

end Switching.Access.Kawski
