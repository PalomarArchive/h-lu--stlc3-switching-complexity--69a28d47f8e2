module
public import MCSSStatementBase

public import TwoNegative

@[expose] public section

/-! Closing arcs. The first positive arc sweeps an interval of size h,
so the multiplier test gives a positive contribution of order h^5.
We retain the error coming from a nonzero initial height. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {h r x y d : ℝ}
namespace Closing

def cost (M : ℝ) := 100000000*M

theorem cost_pos (J : Shape F k) : 0 < cost J.M := by
  have := J.Mpos
  unfold cost
  positivity

structure Small (J : Shape F k) (h : ℝ) : Prop where
  scale : LocalScale J (2*h)
  power : (10*h)^(2*k) ≤ h^5
  loss : 24*J.M*(1+cost J.M)*h ≤ 1/50000000

theorem small (J : Shape F k) : ∀ᶠ h in 𝓝[>] 0, Small J h := by
  have hk := J.order
  have ht : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh : Continuous (fun h : ℝ => 2*h) := by fun_prop
    refine ⟨?_,small_pos.mono fun _ hr => mul_pos (by norm_num : (0:ℝ)<2) hr⟩
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using hh.tendsto (0:ℝ)
  filter_upwards [ht.eventually (local_small J),small_pow (10^(2*k))
    (by norm_num : (0:ℝ) < 1) (by omega : 5 < 2*k),
    small_mul (24*J.M*(1+cost J.M)) (by norm_num : (0:ℝ) < 1/50000000)]
    with h h1 h2 h3
  exact ⟨h1,by rw [mul_pow]; simpa using h2,h3.le⟩

structure Good (U : Room J) (a : State) (h : ℝ) : Prop where
  small : Small J h
  fits : U.Fits a (8*h)
  x0 : a.1 = 0
  e0 : |a.2.1| ≤ h^2/1000
  w0 : |a.2.2| ≤ h^2

theorem Good.pos (ha : Good U a h) : 0 < h := by linarith [ha.small.scale.pos]

structure Near (J : Shape F k) (h : ℝ) (q : State) : Prop where
  local_data : ‖q‖ ≤ J.r
  unit : ‖q‖ ≤ 1
  x : |q.1| ≤ 10*h
  e : |q.2.1| ≤ 1024*h^2
  leading : FirstOrder J (2*h) q

theorem Good.near (ha : Good U a h) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hw : w.time ≤ 8*h) : w.On (Near J h) := by
  have hp := ha.pos
  have hv := Room.rough ha.small.scale w hc (ha.fits.mono (by linarith))
    (by rw [ha.x0,abs_zero]; positivity) (by linarith [ha.e0,sq_nonneg h])
    (by linarith [ha.w0,sq_nonneg h]) (by linarith)
  exact (hv.and (ha.fits.stays w hc hw)).imp fun q hq =>
    ⟨hq.1.1,hq.2.trans U.one,by linarith [hq.1.2.1],
      by linarith [hq.1.2.2.1,abs_nonneg q.2.2],hq.1.2.2.2⟩

theorem Good.height (ha : Good U a h) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hw : w.time ≤ 8*h) (hn : w.On (Near J h)) :
    w.On (fun q => |q.2.2| ≤ 2*|a.2.2|+cost J.M*h^5) ∧
    b.2.2-a.2.2 ≤ cost J.M*h^5 + 48*J.M*h*|a.2.2| := by
  have hm := J.Mpos
  have hp := ha.pos
  have hu := hn.imp fun _ h => h.unit
  obtain ⟨W,hW,hmax⟩ := w.max (show Continuous (fun q : State => |q.2.2|) by fun_prop)
  have hw0 := (abs_nonneg _).trans hW.left
  have h1 := J.z_swing w hc (hn.imp fun _ h => h.local_data) hu
    (hn.imp fun _ h => h.x) ((hn.and hW).imp (Q := Tube (1024*h^2) W)
      fun _ h => ⟨h.1.e,h.2⟩)
  have hpow : (10*h)^(2*k) ≤ h^4 :=
    ha.small.power.trans (pow_le_pow_of_le_one hp.le (by linarith [ha.small.scale.one]) (by decide))
  have h2 : w.On (fun q => |q.2.2-a.2.2| ≤ cost J.M/4*h^5+8*J.M*h*W) := by
    apply h1.imp
    intro q hq
    apply (hq.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hm.le hp.le),
      mul_nonneg hm.le (pow_nonneg hp.le 5)]
  have h3 := hmax _ (h2.imp
    (Q := fun q => |q.2.2| ≤ cost J.M/4*h^5+8*J.M*h*W+|a.2.2|)
    fun _ h => (abs_triangle _ a.2.2).trans (add_le_add h le_rfl))
  have h4 := mul_le_mul_of_nonneg_right ha.small.scale.control hw0
  have h5 := mul_nonneg (cost_pos J).le (pow_nonneg hp.le 5)
  have h6 : W ≤ 2*|a.2.2|+cost J.M*h^5 := by linarith only [h3,h4,h5,abs_nonneg a.2.2]
  refine ⟨hW.imp fun _ ht => ht.trans h6,?_⟩
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hm.le hp.le)
  have h8 := mul_le_mul_of_nonneg_right ha.small.scale.control h5
  linarith only [(abs_le.mp h2.right).2,h7,h8,h5,
    mul_nonneg (mul_nonneg hm.le hp.le) (abs_nonneg a.2.2)]

def penalty (M h z : ℝ) := M*((1+cost M)*h^5+2*|z|)

theorem Good.lift (ha : Good U a h) {s : Leg F 1 a b} (hs : s.h = h)
    (w : Trip F C b c) (hc : ∀ {u}, C u → PC u) (hp : C 1)
    (hw : s.h + w.time ≤ 8*h) :
    h^5/50000000 - 48*J.M*h*|a.2.2| ≤ c.2.2-a.2.2 ∧
    c.2.2-a.2.2 ≤ cost J.M*h^5+48*J.M*h*|a.2.2| := by
  let v := Trip.cons hp s w
  have hn := ha.near v hc hw
  obtain ⟨hh,hu⟩ := ha.height v hc hw hn
  have hm := J.Mpos
  have h1 := ha.pos
  have h2 := cost_pos J
  let D := penalty J.M h a.2.2
  have hD : 0 ≤ D := by unfold D penalty; positivity
  have hlow : v.On (fun q => ∀ u, C u → wt u*q.2.1^2/8-D ≤ (act F u q).2.2) := by
    apply (hn.and hh).imp
    intro q hq u hu
    apply le_trans _ (J.low _ (hc hu) _ hq.1.local_data)
    have hx := (pow_le_pow_left₀ (abs_nonneg _) hq.1.x (2*k)).trans ha.small.power
    unfold D penalty
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hx,hq.2]) hm.le)
  simp only [v,Trip.On] at hlow hn
  have hr : h/2+h/2 ≤ s.h := by linarith
  have hl : 0 ≤ h/2 := by positivity
  have hz : s.On (fun q => q.2.1^2/16-2*D ≤ (act F 1 q).2.2) := by
    intro t ht
    have hh' := hlow.1 _ ht _ hp
    rw [show wt 1 = 1 by norm_num [wt]] at hh'
    linarith only [hh',hD,sq_nonneg (s.g t).2.1]
  have hx (t : ℝ) (ht : t ∈ Ioo (h/2) (h/2+h/2)) :
      h/16-0*|(s.g t).2.1|-D ≤ (-1)*(act F 1 (s.g t)).2.1 := by
    have ht' := Ioo_subset_Icc_self (Ioo_subset_Ioo hl hr ht)
    have ht0 := ht'.1
    have hb := (abs_le.mp ((hn.1 _ ht').leading 1 (Or.inr rfl))).2
    rw [J.ray right_pc (hn.1.imp fun _ h => h.local_data) ht',ha.x0] at hb
    linarith only [hb,hD,ht.1,h1,mul_le_mul_of_nonneg_right (lead_bounds J).2.2.2.1 ht0]
  have hlead := Cost.window (s := s) hl hr (by positivity)
    (by linarith [ha.small.scale.one]) le_rfl (by norm_num) (show 0 ≤ h/16 by positivity)
    (by linarith [ha.small.scale.one]) hD (show |(-1:ℝ)| = 1 by norm_num) hx hz
  have htail := (w.floor (neg_nonpos.mpr hD) (hlow.2.imp fun q h u hu =>
    (show -D ≤ wt u*q.2.1^2/8-D by
      have := (wt_mem (hc hu)).1
      linarith only [show 0 ≤ wt u*q.2.1^2/8 by positivity]).trans (h u hu))).1
  have ht : h^5/20480000 ≤ c.2.2-a.2.2+24*h*D := by
    linarith only [hlead,htail,mul_le_mul_of_nonneg_left hw hD,mul_nonneg hD w.nonneg]
  unfold D penalty at ht
  exact ⟨by linarith only [ht,mul_le_mul_of_nonneg_right ha.small.loss (pow_nonneg h1.le 5),
    pow_nonneg h1.le 5],hu⟩

end Closing

end Switching.Two
