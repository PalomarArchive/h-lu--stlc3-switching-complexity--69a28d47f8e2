module
public import MCSSStatementBase

public import TwoTrack

@[expose] public section

/-! Two-sided estimates, including a potential that charges the vertical drop
on any rising arm. The exponent k stays a parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {E W R : ℝ}

theorem Leg.z_bound {s : Leg F u a b} {D : ℝ}
    (hs : s.On (fun q => |(act F u q).2.2| ≤ D)) :
    s.On (fun q => |q.2.2-a.2.2| ≤ D*s.h) := by
  have hD := (abs_nonneg _).trans hs.left
  intro t ht
  have ho : Ioo 0 t ⊆ Ioo 0 s.h := Ioo_subset_Ioo_right ht.2
  have hh := mvtAbs ht.1 (s.cont.snd.snd.mono (Icc_subset_Icc_right ht.2))
    (d := fun r => (act F u (s.g r)).2.2) (fun r hr => s.dz r (ho hr))
    (fun r hr => hs r (Ioo_subset_Icc_self (ho hr)))
  rw [s.start,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.2 hD)

theorem Trip.deviation (w : Trip F C a b) {P : State → Prop} (hp : w.On P)
    {D : ℝ} (hd : 0 ≤ D) {f : State → ℝ}
    (hs : ∀ {a b : State} {u : ℝ} (s : Leg F u a b), C u → s.On P →
       s.On (fun q => |f q-f a| ≤ D*s.h)) :
    w.On (fun q => |f q-f a| ≤ D*w.time) := by
  induction w with
  | nil => simp [On,time]
  | @cons a c b u hu s w ih =>
    rw [On] at hp
    have h := hs s hu hp.1
    rw [time,On]
    exact ⟨h.imp (fun _ hh => by linarith only [hh,mul_nonneg hd w.nonneg]),
      (ih hp.2).imp (fun _ hh => (abs_sub_le _ (f c) _).trans
        (by linarith only [hh,h.right]))⟩

theorem Trip.increment (w : Trip F C a b) {P : State → Prop} (hp : w.On P)
    {D : ℝ} {f : State → ℝ}
    (hs : ∀ {a b : State} {u : ℝ} (s : Leg F u a b), C u → s.On P →
       f b-f a ≤ D*s.h) :
    f b-f a ≤ D*w.time := by
  induction w with
  | nil => simp [time]
  | cons hu s w ih =>
    rw [On] at hp
    rw [time]
    linarith only [ih hp.2,hs s hu hp.1]

theorem power_even (x : ℝ) (k : ℕ) : |x|^(2*k) = x^(2*k) := (even_two_mul k).pow_abs x

namespace Shape
variable (J : Shape F k)

theorem drive_bound (hu : PC u) (hq : ‖a‖ ≤ J.r) :
    |(act F u a).2.1| ≤ 6*|a.1|+J.M*(|a.2.1|+|a.2.2|) := by
  have hx := (box.mp hq).1
  obtain ⟨hl,hr⟩ := (J.localB _ hx).2
  obtain ⟨hv,hv'⟩ := (J.localv _ hx).2
  have hc : |J.v a.1-u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hh := abs_sub_le (act F u a).2.1 (a.1*J.B a.1*(J.v a.1-u)) 0
  rw [sub_zero,sub_zero] at hh
  apply hh.trans
  rw [add_comm (6*|a.1|)]
  apply add_le_add (J.horiz _ hu _ hq)
  rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < J.B a.1)]
  calc
    _ ≤ |a.1| * 3*2 := mul_le_mul (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) hc (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem z_rate (hu : PC u) (hs : ‖a‖ ≤ J.r) (h1 : ‖a‖ ≤ 1)
    (hx : |a.1| ≤ R) (he : Tube E W a) :
    |(act F u a).2.2| ≤ J.M*(2*E^2+2*R^(2*k)+W) := by
  obtain ⟨hp,hp'⟩ := wt_mem hu
  have hm := J.Mpos
  have hw := he.w
  have hr := (abs_nonneg _).trans hx
  have hy := (box.mp h1).2.1
  have h2 : a.2.1^2 ≤ E^2 := sq_le_sq.mpr (he.1.trans (le_abs_self _))
  have h3 : |a.2.1|^(k+1) ≤ E^2 := by
    have hk := J.order
    exact (pow_le_pow_of_le_one (abs_nonneg _) hy (by omega : 2 ≤ k+1)).trans (by simpa using h2)
  have h4 : |a.1|^(2*k+1) ≤ R^(2*k) :=
    (pow_le_pow_of_le_one (abs_nonneg _) (box.mp h1).1 (Nat.le_succ _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hx _)
  rw [abs_le]
  constructor
  · apply le_trans _ (J.low u hu a hs)
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx (2*k)
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hx' he.2) hm.le
    linarith only [h5,show 0 ≤ wt u*a.2.1^2 by positivity,
      show 0 ≤ J.M*E^2 by positivity, show 0 ≤ J.M*R^(2*k) by positivity]
  · apply (J.high u hu a hs).trans
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 h3) he.2) hm.le
    have h6 := (mul_le_of_le_one_left (show 0 ≤ J.M*a.2.1^2 by positivity) hp').trans
      (mul_le_mul_of_nonneg_left h2 hm.le)
    linarith only [h5,h6,show 0 ≤ wt u*|a.1|^(2*k) by positivity, show 0 ≤ J.M*R^(2*k) by positivity]

theorem z_swing (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (h1 : w.On (fun q => ‖q‖ ≤ 1))
    (hx : w.On (fun q => |q.1| ≤ R)) (he : w.On (Tube E W)) :
    w.On (fun q => |q.2.2-a.2.2| ≤ J.M*(2*E^2+2*R^(2*k)+W)*w.time) := by
  have hm := J.Mpos
  have hw := he.left.w
  have hr := (abs_nonneg _).trans hx.left
  apply w.deviation ((hs.and h1).and (hx.and he)) (by positivity)
  intro a b u s hu hv
  exact Leg.z_bound (hv.imp fun q h => J.z_rate (hc hu) h.1.1 h.1.2 h.2.1 h.2.2)

theorem e_swing (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r))
    (hx : w.On (fun q => |q.1| ≤ R)) (he : w.On (Tube E W)) :
    w.On (fun q => |q.2.1-a.2.1| ≤ (6*R+J.M*(E+W))*w.time) := by
  have hm := J.Mpos
  have hw := he.left.w
  have hy := he.left.e
  have hr := (abs_nonneg _).trans hx.left
  apply w.deviation (hs.and (hx.and he)) (by positivity)
  intro a b u s hu hv
  exact Leg.e_bound (hv.imp fun q h => (J.drive_bound (hc hu) h.1).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.2.1 (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add h.2.2.1 h.2.2.2) hm.le)))

def toll (k : ℕ) (x : ℝ) := x^(2*k+1) / (8*(2*(k:ℝ)+1))
theorem dtoll {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t) (k : ℕ) :
    HasDerivAt (fun z => toll k (f z)) (d*|f t|^(2*k)/8) t := by
  convert (hf.fun_pow (2*k+1)).div_const (8*(2*(k:ℝ)+1)) using 1
  · rfl
  simp only [Nat.add_sub_cancel,power_even,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  field_simp

theorem rising (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (h1 : w.On (fun q => ‖q‖ ≤ 1))
    (hx : w.On (fun q => |q.1| ≤ R)) (he : w.On (Tube E W)) :
    b.2.2+toll k b.1-(a.2.2+toll k a.1) ≤ J.M*(2*E^2+R^(2*k+1)+W)*w.time := by
  let f := fun q : State => q.2.2+toll k q.1
  apply w.increment (f := f) ((hs.and h1).and (hx.and he))
  intro a b u s hu hh
  have hpc := hc hu
  let d := fun t => (act F u (s.g t)).2.2 + u*|(s.g t).1|^(2*k)/8
  have hf : ContinuousOn (fun t => f (s.g t)) (Icc 0 s.h) := by
    have := s.cont
    unfold f toll
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s.h) : HasDerivAt (fun t => f (s.g t)) (d t) t := by
    have hd' := s.dx t ht
    rw [J.dx u hpc _ (hh _ (Ioo_subset_Icc_self ht)).1.1] at hd'
    exact (s.dz _ ht).add (dtoll hd' _)
  obtain ⟨t,ht,heq⟩ := mvt s.pos hf hd
  simp only [s.start,s.finish,sub_zero] at heq
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ s.pos.le
  obtain ⟨⟨h0,hq⟩,h2,htube⟩ := hh _ (Ioo_subset_Icc_self ht)
  obtain ⟨hp,hp'⟩ := wt_mem hpc
  have hm := J.Mpos
  have hy := (box.mp hq).2.1
  have hy2 : (s.g t).2.1^2 ≤ E^2 := sq_le_sq.mpr (htube.1.trans (le_abs_self _))
  have hy3 : |(s.g t).2.1|^(k+1) ≤ E^2 := by
    have hk := J.order
    exact (pow_le_pow_of_le_one (abs_nonneg _) hy (by omega : 2 ≤ k+1)).trans (by simpa using hy2)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 (2*k+1)
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 hy3) htube.2) hm.le
  have h6 := (mul_le_of_le_one_left (show 0 ≤ J.M*(s.g t).2.1^2 by positivity) hp').trans
    (mul_le_mul_of_nonneg_left hy2 hm.le)
  have hu' : u ≤ wt u := by unfold wt; linarith [hpc.2]
  unfold d
  linarith only [h5,h6,J.high u hpc _ h0,mul_le_mul_of_nonneg_right hu'
    (pow_nonneg (abs_nonneg (s.g t).1) (2*k))]
end Shape

end Switching.Two
