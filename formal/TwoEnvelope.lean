module
public import MCSSStatementBase

public import TwoShape

@[expose] public section

/-! Estimates for *every* concrete trip. The maximum may occur in the interior
of a leg. No compactness over the number of concatenations is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

theorem Leg.lower {s : Leg F u a b} {L : ℝ}
    (hs : s.On (fun q => L ≤ (act F u q).2.2)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s.h) :
    L*(y-x) ≤ (s.g y).2.2 - (s.g x).2.2 := by
  have hi : Icc x y ⊆ Icc 0 s.h := Icc_subset_Icc hx hy
  have ho : Ioo x y ⊆ Ioo 0 s.h := Ioo_subset_Ioo hx hy
  exact mvtLower hxy (s.cont.snd.snd.mono hi) (d := fun t => (act F u (s.g t)).2.2)
    (fun t ht => s.dz _ (ho ht)) (fun t ht => hs _ (hi (Ioo_subset_Icc_self ht)))

theorem Leg.endpoint_lower {s : Leg F u a b} {L : ℝ}
    (hs : s.On (fun q => L ≤ (act F u q).2.2)) :
    L*s.h ≤ b.2.2 - a.2.2 := by
  simpa only [s.start,s.finish,sub_zero] using Leg.lower hs le_rfl s.pos.le le_rfl

theorem Trip.floor (w : Trip F C a b) {L : ℝ} (hl : L ≤ 0)
    (ha : w.On (fun q => ∀ u, C u → L ≤ (act F u q).2.2)) :
    L*w.time ≤ b.2.2-a.2.2 ∧
    w.On (fun q => a.2.2 + L*w.time ≤ q.2.2 ∧ q.2.2 ≤ b.2.2 - L*w.time) := by
  induction w with
  | nil => simp [time,On]
  | @cons a c b u hc s w ih =>
    rw [Trip.On] at ha
    have hs : s.On (fun q => L ≤ (act F u q).2.2) := fun _ ht => ha.1 _ ht _ hc
    have hb := Leg.endpoint_lower hs
    obtain ⟨ht,hw⟩ := ih ha.2
    rw [time,On]
    refine ⟨by linarith,?_,?_⟩
    · intro t ht'
      have h1 := Leg.lower hs le_rfl ht'.1 ht'.2
      have h2 := Leg.lower hs ht'.1 ht'.2 le_rfl
      rw [s.start] at h1
      rw [s.finish] at h2
      constructor
      · linarith [mul_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.mpr ht'.2),
          mul_nonpos_of_nonpos_of_nonneg hl w.nonneg]
      · linarith [mul_nonpos_of_nonpos_of_nonneg hl ht'.1]
    · exact hw.imp fun q h => ⟨by linarith only [h.1,hb],
        by linarith only [h.2,mul_nonpos_of_nonpos_of_nonneg hl s.pos.le]⟩

namespace Shape
variable (J : Shape F k)

theorem Mpos : 0 < J.M := by linarith [J.big]

theorem safe (J : Shape F k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ J.M*δ ≤ 1/2 ∧ ∀ {C : Alphabet},
      (∀ {u}, C u → PC u) → ∀ {a b : State} (w : Trip F C a b),
      ‖a‖ ≤ δ → w.time ≤ δ → w.On (fun x => ‖x‖ ≤ J.r) := by
  obtain ⟨l,hl,hs⟩ := short_stays (fun i => (J.smooth i).continuousAt) J.pos
  have hm := J.Mpos
  let δ := min l (min 1 (1/(2*J.M)))
  have hl' : δ ≤ l := min_le_left _ _
  have h1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ 1/(2*J.M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,h1,by linarith [(le_div_iff₀ (by positivity)).mp h2],?_⟩
  intro C h a b w ha hw
  exact hs h w (ha.trans hl') (hw.trans hl')

theorem ray {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {t : ℝ} (ht : t ∈ Icc 0 s.h) : (s.g t).1 = a.1 + u*t := by
  have ho : Ioo 0 t ⊆ Ioo 0 s.h := Ioo_subset_Ioo_right ht.2
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,s.start]
  obtain ⟨z,hz,he⟩ := mvt h (s.cont.fst.mono (Icc_subset_Icc_right ht.2))
    (d := fun r => (act F u (s.g r)).1) (fun r hr => s.dx r (ho hr))
  change (s.g t).1-(s.g 0).1 = (act F u (s.g z)).1*(t-0) at he
  rw [s.start,J.dx u hu _ (hs z (Ioo_subset_Icc_self (ho hz)))] at he
  linarith

theorem ray_end {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r)) :
    b.1 = a.1 + u*s.h := by
  simpa only [s.finish] using J.ray hu hs ⟨s.pos.le,le_rfl⟩

theorem ray_between {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {t : ℝ} (ht : t ∈ Icc 0 s.h) : |(s.g t).1| ≤ max |a.1| |b.1| := by
  have he := J.ray_end hu hs
  rw [J.ray hu hs ht,abs_le]
  have ha := abs_le.mp (le_max_left |a.1| |b.1|)
  have hb := abs_le.mp (le_max_right |a.1| |b.1|)
  rcases le_total u 0 with h|h
  · exact ⟨by linarith [mul_le_mul_of_nonpos_left ht.2 h],
      by linarith [mul_nonpos_of_nonpos_of_nonneg h ht.1]⟩
  · exact ⟨by linarith [mul_nonneg h ht.1],by linarith [mul_le_mul_of_nonneg_left ht.2 h]⟩

theorem radius (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) :
    w.On (fun q => |q.1| ≤ |a.1| + w.time) := by
  induction w with
  | nil => simp [Trip.On,Trip.time]
  | @cons a c b u hu s w ih =>
    rw [Trip.On] at hs
    have hh : s.On (fun q => |q.1| ≤ |a.1|+s.h) := by
      intro t ht
      rw [J.ray (hc hu) hs.1 ht]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left ht.1 (abs_le.mpr (hc hu))).trans ht.2
    rw [Trip.time,Trip.On]
    exact ⟨fun _ ht => by linarith only [hh _ ht,w.nonneg],
      (ih hs.2).imp (fun _ h => by linarith only [h,hh.right])⟩

/-- On a negative-axis trip, all heights have size at most 2 M t r^(2k).
This simultaneously gives the unrestricted upper bound on the depth. -/
theorem negative_tube {z r : ℝ} (w : Trip F C 0 (0,0,z)) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hz : z ≤ 0) (ht : J.M*w.time ≤ 1/2)
    (hx : w.On (fun q => |q.1| ≤ r)) :
    w.On (fun q => |q.2.2| ≤ 2*J.M*w.time*r^(2*k)) := by
  obtain ⟨W,hw,hm⟩ := w.max (show Continuous (fun q : State => |q.2.2|) by fun_prop)
  have hM := J.Mpos
  have hw0 := (abs_nonneg _).trans hw.left
  have hr : 0 ≤ r := (abs_nonneg _).trans hx.left
  let L := -J.M*(r^(2*k)+W)
  have hl : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (by positivity)
  have hfl := (w.floor hl (((hs.and hx).and hw).imp (fun q h u hu => by
    apply le_trans _ (J.low u (hc hu) q h.1.1)
    have hp : 0 ≤ wt u*q.2.1^2/8 := by have := (wt_mem (hc hu)).1; positivity
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h.1.2 (2*k)) h.2) hM.le
    unfold L
    linarith only [hmul,hp]))).2
  have hb : W ≤ -L*w.time := hm _ (hfl.imp (fun q h => by
    change 0+L*w.time ≤ q.2.2 ∧ q.2.2 ≤ z-L*w.time at h
    rw [abs_le]
    constructor <;> linarith))
  have hW : W ≤ 2*J.M*w.time*r^(2*k) := by
    unfold L at hb
    linarith only [hb,mul_le_mul_of_nonneg_right ht hw0]
  exact hw.imp (fun _ h => h.trans hW)

theorem uniform_floor {r : ℝ} (q : State)
    (hs : ‖q‖ ≤ J.r) (hx : |q.1| ≤ r) (hw : |q.2.2| ≤ r^(2*k))
    (hu : PC u) :
    wt u*q.2.1^2/8 - 2*J.M*r^(2*k) ≤ (act F u q).2.2 := by
  apply le_trans _ (J.low _ hu _ hs)
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx (2*k)) hw) J.Mpos.le]
end Shape

end Switching.Two
