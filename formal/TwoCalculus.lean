module
public import MCSSStatementBase

public import TwoFlows

@[expose] public section

/-! Scalar mean-value estimates, compactness along a trip, and a uniform first exit bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

theorem mvt {f d : ℝ → ℝ} {l r : ℝ} (hlr : l < r) (hc : ContinuousOn f (Icc l r))
    (hf : ∀ t ∈ Ioo l r, HasDerivAt f (d t) t) :
    ∃ t ∈ Ioo l r, f r - f l = d t * (r-l) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d hlr hc hf
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hlr).ne').mp he).symm⟩

theorem mvtAbs {f d : ℝ → ℝ} {l r L : ℝ} (hlr : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hf : ∀ t ∈ Ioo l r, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ioo l r, |d t| ≤ L) :
    |f r - f l| ≤ L * (r-l) := by
  rcases hlr.eq_or_lt with rfl|hlr
  · simp
  obtain ⟨t,ht,h⟩ := mvt hlr hc hf
  rw [h,abs_mul,abs_of_pos (sub_pos.mpr hlr)]
  exact mul_le_mul_of_nonneg_right (hd t ht) (sub_pos.mpr hlr).le

theorem mvtLower {f d : ℝ → ℝ} {l r L : ℝ} (hlr : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hf : ∀ t ∈ Ioo l r, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ioo l r, L ≤ d t) :
    L * (r-l) ≤ f r - f l := by
  rcases hlr.eq_or_lt with rfl|hlr
  · simp
  obtain ⟨t,ht,h⟩ := mvt hlr hc hf
  rw [h]
  exact mul_le_mul_of_nonneg_right (hd t ht) (sub_pos.mpr hlr).le

theorem mvtUpper {f d : ℝ → ℝ} {l r L : ℝ} (hlr : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hf : ∀ t ∈ Ioo l r, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ioo l r, d t ≤ L) :
    f r - f l ≤ L * (r-l) := by
  rcases hlr.eq_or_lt with rfl|hlr
  · simp
  obtain ⟨t,ht,h⟩ := mvt hlr hc hf
  rw [h]
  exact mul_le_mul_of_nonneg_right (hd t ht) (sub_pos.mpr hlr).le

theorem box {a : State} {r : ℝ} :
    ‖a‖ ≤ r ↔ |a.1| ≤ r ∧ |a.2.1| ≤ r ∧ |a.2.2| ≤ r := by
  simp [norm_prod_le_iff]

namespace Leg
variable (s : Leg F u a b)
theorem dx (t : ℝ) (ht : t ∈ Ioo 0 s.h) :
    HasDerivAt (fun x => (s.g x).1) (act F u (s.g t)).1 t :=
  px.hasFDerivAt.comp_hasDerivAt _ (s.ode t ht)
theorem dy (t : ℝ) (ht : t ∈ Ioo 0 s.h) :
    HasDerivAt (fun x => (s.g x).2.1) (act F u (s.g t)).2.1 t :=
  py.hasFDerivAt.comp_hasDerivAt _ (s.ode t ht)
theorem dz (t : ℝ) (ht : t ∈ Ioo 0 s.h) :
    HasDerivAt (fun x => (s.g x).2.2) (act F u (s.g t)).2.2 t :=
  pz.hasFDerivAt.comp_hasDerivAt _ (s.ode t ht)

theorem displacement {t M : ℝ} (ht : t ∈ Icc 0 s.h)
    (hm : ∀ r ∈ Ioo 0 t, ‖act F u (s.g r)‖ ≤ M) : ‖s.g t - a‖ ≤ M*t := by
  have hi : Icc 0 t ⊆ Icc 0 s.h := Icc_subset_Icc_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 s.h := Ioo_subset_Ioo_right ht.2
  rw [box]
  have h := s.cont.mono hi
  simpa [s.start] using And.intro
    (mvtAbs ht.1 h.fst (d := fun r => (act F u (s.g r)).1)
      (fun r hr => s.dx r (ho hr)) (fun r hr => (box.mp (hm r hr)).1))
    (And.intro
    (mvtAbs ht.1 h.snd.fst (d := fun r => (act F u (s.g r)).2.1)
      (fun r hr => s.dy r (ho hr)) (fun r hr => (box.mp (hm r hr)).2.1))
    (mvtAbs ht.1 h.snd.snd (d := fun r => (act F u (s.g r)).2.2)
      (fun r hr => s.dz r (ho hr)) (fun r hr => (box.mp (hm r hr)).2.2)))

theorem stays {M r : ℝ} (hm : 0 ≤ M)
    (hv : ∀ x, ‖x‖ ≤ r → ‖act F u x‖ ≤ M) (hs : ‖a‖ + M*s.h < r) :
    s.On (fun x => ‖x‖ ≤ ‖a‖ + M*s.h) := by
  have hfirst : ∀ t ∈ Icc 0 s.h, (∀ l ∈ Ioo 0 t, ‖s.g l‖ ≤ r) →
      ‖s.g t‖ ≤ ‖a‖ + M*s.h := by
    intro t ht hb
    have hd := s.displacement ht (M := M) (fun l hl => hv _ (hb l hl))
    linarith [norm_le_norm_sub_add (s.g t) a, mul_le_mul_of_nonneg_left ht.2 hm]
  have hall : ∀ t ∈ Icc 0 s.h, ‖s.g t‖ ≤ r := by
    intro t ht
    by_contra! he
    let A := Icc 0 s.h ∩ (fun t => ‖s.g t‖) ⁻¹' Ici r
    have hc : IsCompact A := isCompact_Icc.of_isClosed_subset
      (s.cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨l,hl,hmin⟩ := hc.exists_isMinOn ⟨t, ht, he.le⟩ (continuousOn_id)
    have hb := hfirst l hl.1 (fun j hj => le_of_not_gt (fun h =>
      hj.2.not_ge (hmin (show j ∈ A from ⟨⟨hj.1.le, hj.2.le.trans hl.1.2⟩,h.le⟩))))
    exact (hb.trans_lt hs).not_ge hl.2
  exact fun t ht => hfirst t ht (fun l hl => hall l ⟨hl.1.le, hl.2.le.trans ht.2⟩)
end Leg

theorem Trip.stays (w : Trip F C a b) {M r : ℝ} (hm : 0 ≤ M)
    (hv : ∀ u, C u → ∀ x, ‖x‖ ≤ r → ‖act F u x‖ ≤ M) (hs : ‖a‖ + M*w.time < r) :
    w.On (fun x => ‖x‖ < r) := by
  induction w with
  | nil a => simpa [Trip.On,Trip.time] using hs
  | @cons a b c u hu s w ih =>
    rw [Trip.time] at hs
    have hh : ‖a‖ + M*s.h < r := by nlinarith only [hs,mul_nonneg hm w.nonneg]
    have hx := s.stays hm (hv _ hu) hh
    rw [Trip.On]
    exact ⟨fun t ht => lt_of_le_of_lt (hx t ht) hh,ih (by linarith only [hs,hx.right])⟩

theorem Trip.max (w : Trip F C a b) {f : State → ℝ} (hc : Continuous f) :
    ∃ m : ℝ, w.On (fun q => f q ≤ m) ∧
      ∀ M : ℝ, w.On (fun q => f q ≤ M) → m ≤ M := by
  induction w with
  | nil a => exact ⟨f a,le_rfl,fun _ h => h⟩
  | cons _ s w ih =>
    obtain ⟨m,hm,he⟩ := ih
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.pos.le)
      (hc.comp_continuousOn s.cont)
    refine ⟨Max.max (f (s.g t)) m,?_,?_⟩
    · rw [Trip.On]
      exact ⟨fun _ hv => le_max_of_le_left (hmax hv),
        hm.imp (fun _ h => le_max_of_le_right h)⟩
    · intro M h
      rw [Trip.On] at h
      exact max_le (h.1 t ht) (he _ h.2)

end Switching.Two
