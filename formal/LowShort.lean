module
public import MCSSStatementBase

public import LowWords

@[expose] public section

/-! Uniform first exit and attained maximal displacement. The finite family is only assumed regular at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b : E} {f : E → E} {i : ι} {t T S : ℝ} {k m : ℕ}

lemma pos_right : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

lemma small {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ x in 𝓝[>] 0, P x := h.filter_mono nhdsWithin_le_nhds

lemma tiny {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, P x) :
    ∃ x > (0:ℝ), P x := (pos_right.and h).exists

omit [NormedSpace ℝ E] in
lemma box {P : ℝ × E → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∃ r > (0:ℝ), ∀ t x, |t| ≤ r → ‖x‖ ≤ r → P (t,x) := by
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact ⟨r,hr,fun t x ht hx => he (by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le ht hx)⟩

omit [NormedSpace ℝ E] in
lemma nr {P : E → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ r > (0:ℝ), ∀ x, ‖x‖ ≤ r → P x := by
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact ⟨r,hr,fun _ hx => he (mem_closedBall_zero_iff.mpr hx)⟩

lemma bound_eventually {X : Type} {l : Filter X} {P : ℝ → X → Prop}
    (h : ∀ᶠ c in atTop, ∀ᶠ x in l, P c x) : ∃ c > (0:ℝ), ∀ᶠ x in l, P c x :=
  ((eventually_gt_atTop 0).and h).exists

lemma Arc.cont (s : Arc f a b) : ContinuousOn s.g (Icc 0 s.h) :=
  fun t ht => (s.ode t ht).continuousWithinAt

lemma Arc.deriv (s : Arc f a b) (ht : t ∈ Ioo 0 s.h) :
    HasDerivAt s.g (f (s.g t)) t :=
  (s.ode _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma Arc.move (s : Arc f a b) (ht : t ∈ Icc 0 s.h) {M : ℝ}
    (hv : ∀ u ∈ Icc 0 t, ‖f (s.g u)‖ ≤ M) : ‖s.g t - a‖ ≤ M*t := by
  have hd (u) (hu : u ∈ Icc 0 t) : HasDerivWithinAt s.g (f (s.g u)) (Icc 0 t) u :=
    (s.ode u (Icc_subset_Icc_right ht.2 hu)).mono (Icc_subset_Icc_right ht.2)
  simpa [s.start] using norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun u hu => hv u (Ico_subset_Icc_self hu)) t (right_mem_Icc.mpr ht.1)

lemma Arc.stays (s : Arc f a b) {r M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ M) (ha : ‖a‖ + M*s.h < r) :
    ∀ t ∈ Icc 0 s.h, ‖s.g t‖ ≤ ‖a‖ + M*s.h := by
  have step (t : ℝ) (ht : t ∈ Icc 0 s.h) (hc : ∀ u ∈ Ico 0 t, ‖s.g u‖ ≤ r) :
      ‖s.g t‖ ≤ ‖a‖ + M*s.h := by
    have hd (u) (hu : u ∈ Icc 0 t) : HasDerivWithinAt s.g (f (s.g u)) (Icc 0 t) u :=
      (s.ode u (Icc_subset_Icc_right ht.2 hu)).mono (Icc_subset_Icc_right ht.2)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun u hu => hf _ (hc u hu))
      t (right_mem_Icc.mpr ht.1)
    rw [s.start,sub_zero] at hh
    linarith only [hh,norm_le_norm_sub_add (s.g t) a, mul_le_mul_of_nonneg_left ht.2 hM]
  have stay (t : ℝ) (ht : t ∈ Icc 0 s.h) : ‖s.g t‖ ≤ r := by
    by_contra! hn
    let A := Icc 0 s.h ∩ (fun t => ‖s.g t‖) ⁻¹' Ici r
    have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
      (s.cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨u,hu,hm⟩ := hA.exists_isMinOn ⟨t,ht,hn.le⟩ continuousOn_id
    have hh := step u hu.1 (fun v hv => le_of_not_gt fun he =>
      hv.2.not_ge (hm (show v ∈ A from ⟨⟨hv.1,hv.2.le.trans hu.1.2⟩,he.le⟩)))
    exact (hh.trans_lt ha).not_ge hu.2
  exact fun t ht => step t ht fun u hu => stay u ⟨hu.1,hu.2.le.trans ht.2⟩

lemma Trip.stays (w : Trip V a b) {r M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i x, ‖x‖ ≤ r → ‖V i x‖ ≤ M) (ha : ‖a‖ + M*w.time < r) :
    w.On (fun x => ‖x‖ ≤ r) := by
  induction w with
  | nil => simpa [time,On] using ha.le
  | @cons x y z i s w ih =>
    rw [time] at ha
    have h : ‖x‖ + M*s.h < r := by
      exact lt_of_le_of_lt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right w.nonneg) hM)) ha
    have hs := s.stays hM (hf i) h
    have hb := hs s.h (right_mem_Icc.mpr s.pos.le)
    rw [s.finish] at hb
    exact ⟨fun u hu => (hs u hu).trans h.le,ih (by linarith)⟩

lemma Trip.On.mono {P Q : E → Prop} {w : Trip V a b} (h : w.On P)
    (hPQ : ∀ x, P x → Q x) : w.On Q := by
  induction w with
  | nil => exact hPQ _ h
  | cons i s w ih => exact ⟨fun t ht => hPQ _ (h.1 t ht),ih h.2⟩

lemma Trip.On.last {P : E → Prop} {w : Trip V a b} (h : w.On P) : P b := by
  induction w with
  | nil => exact h
  | cons _ _ _ ih => exact ih h.2

lemma Trip.max (w : Trip V a b) : ∃ R : ℝ, 0 ≤ R ∧ w.On (fun x => ‖x‖ ≤ R) ∧
    ∀ r : ℝ, w.On (fun x => ‖x‖ ≤ r) → R ≤ r := by
  induction w with
  | nil x => exact ⟨‖x‖,norm_nonneg _,le_rfl,fun _ h => h⟩
  | cons i s w ih =>
    obtain ⟨R,hR,hb,hr⟩ := ih
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.pos.le) s.cont.norm
    refine ⟨Max.max ‖s.g t‖ R,le_max_of_le_right hR,⟨?_,hb.mono fun _ hx =>
      le_max_of_le_right hx⟩,?_⟩
    · exact fun _ hu => le_max_of_le_left (hm hu)
    · exact fun r h => max_le (h.1 _ ht) (hr r h.2)

lemma Regular.locality [Finite ι] (hV : Regular V) {P : E → Prop}
    (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ b, ∀ w : Trip V 0 b, w.time < T → w.On P := by
  obtain ⟨M,hM,hm⟩ := bound_eventually (P := fun M x => ∀ i, ‖V i x‖ ≤ M) (l := 𝓝 (0:E)) (by
    simp only [eventually_all]
    exact fun i => (eventually_gt_atTop _).mono fun _ hi =>
      ((hV i).continuousAt.norm.eventually (gt_mem_nhds hi)).mono fun _ hh => le_of_lt hh)
  obtain ⟨r,hr,he⟩ := nr (hp.and hm)
  filter_upwards [small (show ∀ᶠ T : ℝ in 𝓝 0, M*T < r from
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr)))] with T hT b w hw
  exact (w.stays hM.le (r := r) (fun i x hx => (he x hx).2 i)
    (by simpa using (mul_lt_mul_of_pos_left hw hM).trans hT)).mono fun x hx => (he x hx).1

end Switching.Low

