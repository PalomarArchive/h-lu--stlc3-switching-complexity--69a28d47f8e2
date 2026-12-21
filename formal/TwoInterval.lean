module
public import MCSSStatementBase

public import TwoTrack

@[expose] public section

/-! One exact constant-amplitude cell. The Cauchy mean-value theorem balances
the leading signed error, while |v(x)-u| is O(cell width) throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J}

theorem prim_on {x y : ℝ} (h : x ≤ y) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc x y)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc x y, HasDerivAt g (f t) t := by
  let v := (Icc x y).domRestrict f ∘ projIcc x y h
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  let g := fun t : ℝ => ∫ z in (0:ℝ)..t, v z
  have hd (t : ℝ) : HasDerivAt g (v t) t := intervalIntegral.integral_hasDerivAt_right
    (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  refine ⟨g,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,?_⟩
  intro t ht
  simpa only [v,Function.comp_apply,projIcc_of_mem _ ht,domRestrict_apply] using hd t

namespace Shape
variable (J : Shape F k)

theorem balance {x y : ℝ} (h : x < y) (hs : y ≤ 0 ∨ 0 ≤ x)
    (hx : |x| ≤ J.r) (hy : |y| ≤ J.r) :
    ∃ (c : ℝ) (P : ℝ → ℝ), c ∈ Ioo x y ∧ Continuous P ∧ P y = P x ∧
    ∀ z ∈ Icc x y, HasDerivAt P (z*J.B z*(J.v z-J.v c)) z := by
  have hxy (z : ℝ) (hz : z ∈ Icc x y) : |z| ≤ J.r :=
    abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1,hz.2.trans (abs_le.mp hy).2⟩
  have hc : ContinuousOn (fun z => z*J.B z) (Icc x y) :=
    continuousOn_id.mul (fun z hz => (J.localB _ (hxy _ hz)).1.continuousWithinAt)
  have hv : ContinuousOn J.v (Icc x y) := fun z hz =>
    (J.localv _ (hxy _ hz)).1.continuousWithinAt
  obtain ⟨f,hf,df⟩ := prim_on h.le (hc.mul hv)
  obtain ⟨g,hg,dg⟩ := prim_on h.le hc
  obtain ⟨c,hc',he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun z => z*J.B z*J.v z) h hf.continuousOn (fun t ht => df _ (Ioo_subset_Icc_self ht))
    g (fun z => z*J.B z) hg.continuousOn (fun t ht => dg _ (Ioo_subset_Icc_self ht))
  have hn : c ≠ 0 := by rcases hs with h|h <;> linarith [hc'.1,hc'.2]
  have hB := (J.localB _ (hxy _ (Ioo_subset_Icc_self hc'))).2.1
  refine ⟨c,fun z => f z - g z * J.v c,hc',hf.sub (hg.mul continuous_const),?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero hn (show J.B c ≠ 0 by linarith))
    linarith only [he]
  · intro z hz
    rw [mul_sub]
    exact (df _ hz).sub ((dg _ hz).mul_const _)

theorem mean_cell_error {s : Leg F u a b} (hu : PC u) (hp : 0 < u)
    (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {P : ℝ → ℝ} (hc : Continuous P) (he : P b.1 = P a.1)
    (hd : ∀ x ∈ Icc a.1 b.1, HasDerivAt P (x*J.B x*(J.v x-u)) x)
    {E W : ℝ} (ht : s.On (Tube E W)) :
    |b.2.1-a.2.1| ≤ J.M*(E+W)*s.h := by
  let f := fun t => (s.g t).2.1 - P (s.g t).1 / u
  let d := fun t => (act F u (s.g t)).2.1 - (s.g t).1*J.B (s.g t).1*(J.v (s.g t).1-u)
  have cf : ContinuousOn f (Icc 0 s.h) := s.cont.snd.fst.sub
    ((hc.comp_continuousOn s.cont.fst).div_const u)
  have df (t : ℝ) (h : t ∈ Ioo 0 s.h) : HasDerivAt f (d t) t := by
    have hq := hs t (Ioo_subset_Icc_self h)
    have hx := s.dx t h
    rw [J.dx u hu _ hq] at hx
    have hi : (s.g t).1 ∈ Icc a.1 b.1 := by
      rw [J.ray hu hs (Ioo_subset_Icc_self h), J.ray_end hu hs]
      exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le h.1.le),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h.2.le hp.le)⟩
    have hder := ((hd _ hi).comp t hx).div_const u
    rw [mul_div_cancel_right₀ _ hp.ne'] at hder
    exact (s.dy _ h).sub hder
  have dd (t : ℝ) (h : t ∈ Ioo 0 s.h) : |d t| ≤ J.M*(E+W) := by
    have hh := ht _ (Ioo_subset_Icc_self h)
    exact (J.horiz _ hu _ (hs _ (Ioo_subset_Icc_self h))).trans
      (mul_le_mul_of_nonneg_left (add_le_add hh.1 hh.2) J.Mpos.le)
  simpa [f,s.start,s.finish,he] using mvtAbs s.pos.le cf df dd

end Shape

theorem Room.interval_cell {x y R : ℝ} (h : x < y) (he : y ≤ 0 ∨ 0 ≤ x)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ U.d) (ha : a.1 = x)
    (hf : U.Fits a (4*(y-x))) :
    ∃ (b : State) (w : Trip F PC a b), b.1 = y ∧ w.time ≤ 4*(y-x) ∧ w.len ≤ 2 ∧
      Tracks w U.L 0 (120*R*(y-x)^2) := by
  obtain ⟨c,P,hc,hP,hend,hd⟩ := J.balance h he (hx.trans (hR.trans U.data)) (hy.trans (hR.trans U.data))
  have hc' : |c| ≤ J.r := abs_le.mpr
    ⟨(abs_le.mp (hx.trans (hR.trans U.data))).1.trans hc.1.le,
     hc.2.le.trans (abs_le.mp (hy.trans (hR.trans U.data))).2⟩
  let u := J.v c
  have hv : u ∈ Icc (1/4:ℝ) (3/4) := (J.localv c hc').2
  obtain ⟨hv0,hv1⟩ := hv
  have hp : 0 < u := by linarith
  have hu : PC u := ⟨by linarith,by linarith⟩
  let t := (y-x)/u
  have ht : 0 < t := div_pos (sub_pos.mpr h) hp
  have ht' : t ≤ 4*(y-x) := (div_le_iff₀ hp).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hv0 (sub_nonneg.mpr h.le)])
  let s := hf.leg hu ht ht'
  have hs : s.On (fun q => ‖q‖ ≤ J.r) := hf.leg_data hu ht ht'
  have hb : (U.run u a t).1 = y := by
    rw [hf.end_x hu ht ht',ha,show u*t = y-x from mul_div_cancel₀ _ hp.ne']; ring
  refine ⟨_,s.trip (C := PC) hu,hb,by rw [Leg.trip_time]; exact ht',by simp,?_⟩
  intro E W hq
  have hq' : s.On (Tube E W) := by
    unfold Leg.trip at hq; rw [Trip.On] at hq; exact hq.1
  have h0 := hq'.left.e
  have h1 := hq'.left.w
  have hl := J.mean_cell_error hu hp hs hP (by rwa [hb,ha])
    (by rw [ha,hb]; exact hd) hq'
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hx
  have hd' : s.On (fun q => |(act F u q).2.1| ≤ J.M*(E+W)+30*R*(y-x)) := by
    intro z hz
    have hqz := hs _ hz
    have hz1 : (s.g z).1 ∈ Icc x y := by
      rw [J.ray hu hs hz,ha]
      have ht1 : z ≤ t := hz.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hz.1),by
        linarith [mul_le_mul_of_nonneg_left ht1 hp.le,show u*t=y-x from mul_div_cancel₀ _ hp.ne']⟩
    have hzc : |(s.g z).1-c| ≤ y-x := abs_le.mpr ⟨by linarith [hz1.1,hc.2],by linarith [hz1.2,hc.1]⟩
    have hzx := (box.mp hqz).1
    have hzr : |(s.g z).1| ≤ R := abs_le.mpr
      ⟨(abs_le.mp hx).1.trans hz1.1,hz1.2.trans (abs_le.mp hy).2⟩
    obtain ⟨hl,hb⟩ := (J.localB _ hzx).2
    have hvz := (J.slope _ _ hzx hc').2.trans (mul_le_mul_of_nonneg_left hzc (by norm_num))
    have hh := J.horiz _ hu _ hqz
    have hez := hq' z hz
    have hv' : |(s.g z).1*J.B (s.g z).1*(J.v (s.g z).1-u)| ≤ 30*R*(y-x) := by
      rw [abs_mul,abs_mul,abs_of_pos (show 0 < J.B (s.g z).1 by linarith)]
      calc
        _ ≤ R*3*(10*(y-x)) := by gcongr
        _ = _ := by ring
    have hi := abs_sub_le (act F u (s.g z)).2.1
      ((s.g z).1*J.B (s.g z).1*(J.v (s.g z).1-u)) 0
    rw [sub_zero,sub_zero] at hi
    exact hi.trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add hez.1 hez.2) J.Mpos.le)) hv')
  have hh := mul_le_mul_of_nonneg_right U.big (add_nonneg h0 h1)
  rw [Leg.trip_time,add_zero]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right hh ht.le),?_⟩
  have hsw := (Leg.e_bound hd').imp (Q := fun q =>
    |q.2.1-a.2.1| ≤ U.L*(E+W)*s.h+120*R*(y-x)^2) fun q hv => by
      change _ ≤ _ * t at hv
      change _ ≤ _ * t + _
      linarith only [hv,mul_le_mul_of_nonneg_right hh ht.le,
        mul_le_mul_of_nonneg_left ht' (mul_nonneg hR0 (sub_nonneg.mpr h.le))]
  exact ⟨hsw,hsw.right⟩

end Switching.Two
