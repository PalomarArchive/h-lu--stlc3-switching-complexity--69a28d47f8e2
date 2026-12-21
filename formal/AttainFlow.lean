module
public import MCSSStatementBase

public import SharpUpper

@[expose] public section

/-! The previously chosen Picard solutions depend continuously on a varying
constant amplitude, by a uniform comparison on a common time interval. -/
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
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}


theorem state_mvt {g f : ℝ → State} (ht : 0 ≤ t) (hc : ContinuousOn g (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (f s) s) (hb : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ M) :
    ‖g t-g 0‖ ≤ M*t := by
  have h (p : State →L[ℝ] ℝ) (hp : ∀ q, ‖q‖ ≤ M → |p q| ≤ M) :
      |p (g t)-p (g 0)| ≤ M*t := by
    simpa [Function.comp] using mvtAbs ht (p.continuous.comp_continuousOn hc)
      (d := fun s => p (f s))
      (fun s hs => p.hasFDerivAt.comp_hasDerivAt _ (hd s hs)) (fun s hs => hp _ (hb s hs))
  exact box.mpr ⟨h px (fun _ h => (box.mp h).1),h py (fun _ h => (box.mp h).2.1),
    h pz (fun _ h => (box.mp h).2.2)⟩

namespace Room
variable {v : ℝ}

theorem amp_bound (U : Room J) (u v : ℝ) (ha : ‖a‖ ≤ U.d) :
    ‖act F u a-act F v a‖ ≤ U.L*|u-v| := by
  have h₁ : ‖F false a‖ ≤ U.L := by simpa using U.bounded _ left_pc _ ha
  have h₂ : ‖F true a‖ ≤ U.L := by simpa using U.bounded _ right_pc _ ha
  rw [act,act,add_sub_add_comm,← sub_smul,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [show (1-wt u)-(1-wt v) = -((u-v)/2) by unfold wt; ring,
    show wt u-wt v = (u-v)/2 by unfold wt; ring,norm_smul,norm_smul,norm_neg,
    Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (u-v)),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg (u-v))]

theorem Fits.run_bound (ha : U.Fits a h) (hh : 0 < h) (hs : U.L*h ≤ 1/2)
    (hu : PC u) (hv : PC v) (ht : t ∈ Icc 0 h) :
    ‖U.run u a t-U.run v a t‖ ≤ |u-v| := by
  let p := ha.leg hu hh le_rfl
  let q := ha.leg hv hh le_rfl
  let g := fun t => p.g t-q.g t
  let f := fun t => act F u (p.g t)-act F v (q.g t)
  have hc : ContinuousOn g (Icc 0 h) := p.cont.sub q.cont
  obtain ⟨s,hs',hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hh.le) hc.norm
  have hg₀ : g 0 = 0 := by simp only [g,p.start,q.start,sub_self]
  have hd (r : ℝ) (hr : r ∈ Ioo 0 s) : HasDerivAt g (f r) r := by
    have hr' : r ∈ Ioo 0 h := ⟨hr.1,hr.2.trans_le hs'.2⟩
    exact (p.ode r hr').sub (q.ode r hr')
  have hb (r : ℝ) (hr : r ∈ Ioo 0 s) : ‖f r‖ ≤ U.L*‖g s‖+U.L*|u-v| := by
    have hr' : r ∈ Icc 0 h := ⟨hr.1.le,hr.2.le.trans hs'.2⟩
    have hp : ‖p.g r‖ ≤ U.d := ha.leg_on hu hh le_rfl _ hr'
    have hq : ‖q.g r‖ ≤ U.d := ha.leg_on hv hh le_rfl _ hr'
    have h₁ := dist_triangle (act F u (p.g r)) (act F u (q.g r)) (act F v (q.g r))
    simp only [dist_eq_norm] at h₁
    exact h₁.trans
      (add_le_add ((U.lip _ hu _ _ hp hq).trans
        (mul_le_mul_of_nonneg_left (hm hr') U.Lpos.le)) (U.amp_bound _ _ hq))
  have h₁ := state_mvt hs'.1 (hc.mono (Icc_subset_Icc_right hs'.2)) hd hb
  rw [hg₀,sub_zero] at h₁
  have hl := U.Lpos
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hs'.2 (by positivity))
  apply le_trans (show ‖g t‖ ≤ ‖g s‖ from hm ht)
  linarith only [h₂,mul_le_mul_of_nonneg_right hs (norm_nonneg (g s)),
    mul_le_mul_of_nonneg_right hs (abs_nonneg (u-v))]

theorem Fits.vary (ha : U.Fits a h) (hh : 0 < h) (hs : U.L*h ≤ 1/2)
    {S : Set ℝ} {t : ℝ → ℝ} (hc : ContinuousOn t S) (hu : ∀ u ∈ S, PC u)
    (ht : ∀ u ∈ S, t u ∈ Icc 0 h) :
    ContinuousOn (fun u => U.run u a (t u)) S := by
  intro u hx
  have hc' := U.continuous_run (hu _ hx) (continuousOn_const (c := a)) hc
    (fun _ hv => ⟨(ht _ hv).1,ha.mono (ht _ hv).2⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp (hc' u hx) (ε/2) (by positivity)
  refine ⟨min δ (ε/2),by positivity,?_⟩
  intro v hv hs'
  have h₁ := hb hv (lt_min_iff.mp hs').1
  have h₂ : dist (U.run v a (t v)) (U.run u a (t v)) < ε/2 := by
    rw [dist_eq_norm]
    apply (ha.run_bound hh hs (hu v hv) (hu u hx) (ht _ hv)).trans_lt
    simpa [Real.dist_eq] using (lt_min_iff.mp hs').2
  exact (dist_triangle _ (U.run u a (t v)) _).trans_lt (by linarith only [h₁,h₂])
end Room

end Switching.Two
