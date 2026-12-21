module
public import MCSSStatementBase

public import TwoCost

@[expose] public section

/-! Quantitative crossing estimates. One leg is tested near the larger endpoint
in absolute value. An almost stationary positive leg and a fast positive leg
are both allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

def orient (x : ℝ) := if x < 0 then (-1:ℝ) else 1
@[simp] theorem orient_abs (x : ℝ) : |orient x| = 1 := by unfold orient; split <;> norm_num
theorem orient_mul (x : ℝ) : orient x * x = |x| := by
  by_cases h : x < 0
  · simp [orient,h,abs_of_neg h]
  · simp [orient,h,abs_of_nonneg (not_lt.mp h)]

theorem orient_near (x y : ℝ) : |x|-|y-x| ≤ orient x * y := by
  have h := neg_le_abs (orient x*(y-x))
  rw [abs_mul,orient_abs,one_mul,mul_sub,orient_mul] at h
  linarith

namespace Shape
variable (J : Shape F k)

theorem change_x {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {x y : ℝ} (hx : x ∈ Icc 0 s.h) (hy : y ∈ Icc 0 s.h) :
    (s.g y).1 - (s.g x).1 = u*(y-x) := by
  rw [J.ray hu hs hx,J.ray hu hs hy]; ring

theorem gap_centres {x y u L ℓ : ℝ}
    (hx : |x| ≤ J.r) (hy : |y| ≤ J.r) (hxy : y-x = u*(ℓ/8))
    (hu : 0 < u) (hl : 0 < ℓ) (hs : L ≤ 1) (hg : L = ℓ ∨ u = 1) :
    L/20000 ≤ |J.v x-u| ∨ L/20000 ≤ |J.v y-u| := by
  obtain ⟨hv,hv'⟩ := (J.localv x hx).2
  by_cases he : u = 1
  · left; linarith [neg_le_abs (J.v x-u)]
  have h := hg.resolve_right he
  by_cases he' : u ≤ 1/8
  · left; linarith [le_abs_self (J.v x-u)]
  have hl' : ℓ/64 ≤ y-x := by nlinarith
  have hd := (J.slope y x hy hx).1
  by_contra! hh
  have hi := abs_sub_le (J.v y) u (J.v x)
  rw [abs_sub_comm u (J.v x)] at hi
  linarith [le_abs_self (y-x)]

theorem band_center {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {ℓ L : ℝ} (hℓ : ℓ = u*s.h) (hp : 0 < u) (hl' : L ≤ 1)
    (hg : L = ℓ ∨ u = 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l+ℓ/1000000 ≤ s.h ∧
      max |a.1| |b.1|/2 ≤ |(s.g l).1| ∧ L/20000 ≤ |J.v (s.g l).1-u| := by
  have hpos : 0 < ℓ := hℓ.symm ▸ mul_pos hp s.pos
  have hlen : ℓ ≤ s.h := by rw [hℓ]; exact mul_le_of_le_one_left s.pos.le hu.2
  have hb := J.ray_end hu hs
  let R := max |a.1| |b.1|
  have hr : ℓ ≤ 2*R := by
    have ha : |a.1| ≤ R := le_max_left _ _
    have hc : |b.1| ≤ R := le_max_right _ _
    linarith [le_abs_self b.1,neg_le_abs a.1]
  obtain ⟨l,h0,h1,h2⟩ : ∃ l, 0 ≤ l ∧ l+ℓ/4 ≤ s.h ∧
      ∀ t ∈ Icc l (l+ℓ/4), R/2 ≤ |(s.g t).1| := by
    rcases le_total |a.1| |b.1| with h|h
    · have hR : R = |b.1| := max_eq_right h
      refine ⟨s.h-ℓ/4,by linarith,by linarith,?_⟩
      intro t ht
      have ht' : t ∈ Icc 0 s.h := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hq := J.ray hu hs ht'
      have hd : b.1-(s.g t).1 = u*(s.h-t) := by linarith
      have h3 := abs_sub_le b.1 (s.g t).1 0
      rw [hd,abs_mul,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr ht'.2),sub_zero,sub_zero] at h3
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht'.2) hu.2,ht.1]
    · have hR : R = |a.1| := max_eq_left h
      refine ⟨0,le_rfl,by linarith,?_⟩
      intro t ht
      have ht' : t ∈ Icc 0 s.h := ⟨ht.1,by linarith [ht.2]⟩
      have hd : (s.g t).1-a.1 = u*t := by linarith [J.ray hu hs ht']
      have h3 := abs_sub_le a.1 (s.g t).1 0
      rw [abs_sub_comm a.1 (s.g t).1,hd,abs_mul,abs_of_pos hp,abs_of_nonneg ht'.1,sub_zero,sub_zero] at h3
      linarith [mul_le_of_le_one_left ht'.1 hu.2,ht.2]
  have ha : l ∈ Icc 0 s.h := ⟨h0,by linarith⟩
  have hc : l+ℓ/8 ∈ Icc 0 s.h := ⟨by linarith,by linarith⟩
  have he := J.change_x hu hs ha hc
  rw [add_sub_cancel_left] at he
  rcases J.gap_centres (box.mp (hs _ ha)).1 (box.mp (hs _ hc)).1 he hp hpos hl' hg with h|h
  · exact ⟨l,h0,by linarith,h2 l ⟨le_rfl,by linarith⟩,h⟩
  · exact ⟨l+ℓ/8,by linarith,by linarith,h2 _ ⟨by linarith,by linarith⟩,h⟩

theorem band_sign {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {ℓ L R l t : ℝ} (hp : 0 < u) (hl : ℓ ≤ L) (hr : ℓ ≤ 2*R)
    (h0 : 0 ≤ l) (h1 : l+ℓ/1000000 ≤ s.h) (hx : R/2 ≤ |(s.g l).1|)
    (hv : L/20000 ≤ |J.v (s.g l).1-u|) (ht : t ∈ Ioo l (l+ℓ/1000000)) :
    R*L/1000000 ≤ (orient (s.g l).1 * orient (J.v (s.g l).1-u)) *
      ((s.g t).1*J.B (s.g t).1*(J.v (s.g t).1-u)) := by
  obtain ⟨ht0,ht1⟩ := ht
  have hl' : l ∈ Icc 0 s.h := ⟨h0,by linarith⟩
  have ht' : t ∈ Icc 0 s.h := ⟨by linarith,by linarith⟩
  have hdx : |(s.g t).1 - (s.g l).1| ≤ ℓ/1000000 := by
    rw [J.change_x hu hs hl' ht',abs_mul,abs_of_pos hp,abs_of_pos (sub_pos.mpr ht0)]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht0.le) hu.2]
  have hdt := (box.mp (hs _ ht')).1
  have hdl := (box.mp (hs _ hl')).1
  have hdv := (J.slope _ _ hdt hdl).2
  have hxx : R/4 ≤ orient (s.g l).1 * (s.g t).1 :=
    le_trans (by linarith) (orient_near _ _)
  have hvv : L/40000 ≤ orient (J.v (s.g l).1-u) * (J.v (s.g t).1-u) := by
    apply le_trans _ (orient_near _ _)
    rw [sub_sub_sub_cancel_right]
    linarith
  have hr0 : 0 ≤ R := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hB := (J.localB _ hdt).2.1
  have hprod := mul_le_mul (mul_le_mul hxx hB (by norm_num) (by linarith))
    hvv (by positivity) (mul_nonneg (by linarith) (by linarith))
  linarith only [hprod,mul_nonneg hr0 hl0]

end Shape

end Switching.Two
