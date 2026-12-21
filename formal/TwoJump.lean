module
public import MCSSStatementBase

public import TwoShort

@[expose] public section

/-! A single actual minus arc joins the two arms. Its time is selected at
a zero of e, not at an approximate node of a relaxed trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {R K W : ℝ}

theorem lead_bounds (J : Shape F k) :
    1 ≤ lead J (-1) ∧ lead J (-1) ≤ 6 ∧ -3 ≤ lead J 1 ∧ lead J 1 ≤ -1/4 ∧
      lead J (-1) - lead J 1 = 2*J.B 0 ∧ 1 ≤ J.B 0 := by
  have h0 : |(0:ℝ)| ≤ J.r := by simpa using J.pos.le
  obtain ⟨h1,h2⟩ := (J.localB _ h0).2
  obtain ⟨h3,h4⟩ := (J.localv _ h0).2
  unfold lead
  refine ⟨?_,?_,?_,?_,by ring,h1⟩ <;> nlinarith

def tailCost (k : ℕ) : ℝ := 5^(2*k+1)+256^(k+1)
def jumpCost (M K : ℝ) (k : ℕ) := 2*(K+4*M*tailCost k)

theorem tailCost_pos (k : ℕ) : 0 < tailCost k := by unfold tailCost; positivity

theorem jumpCost_pos {M K : ℝ} (hm : 0 < M) (hk : 0 < K) (k : ℕ) :
    0 < jumpCost M K k := by have := tailCost_pos k; unfold jumpCost; positivity

theorem Shape.inactive (J : Shape F k) (hr : 0 < R) (hR : R ≤ 1)
    (hs : ‖a‖ ≤ J.r) (hx : |a.1| ≤ 5*R) (he : |a.2.1| ≤ 256*R^2) (hw : |a.2.2| ≤ W) :
    |(act F (-1) a).2.2| ≤ J.M*(tailCost k*R^(2*k)+W) ∧
    (act F (-1) a).2.2 ≤ J.M*(tailCost k*R^(2*k+1)+W) := by
  have hp := J.Mpos
  have h1 := J.low _ left_pc _ hs
  have h2 := J.high _ left_pc _ hs
  rw [show wt (-1) = 0 by norm_num [wt],zero_mul,zero_div,zero_sub] at h1
  rw [show wt (-1) = 0 by norm_num [wt],zero_mul,zero_add] at h2
  have he' : |a.2.1|^(k+1) ≤ 256^(k+1)*R^(2*k+1) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) he _).trans
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hR (by omega)) (by positivity)
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx (2*k+1)
  rw [mul_pow] at hx'
  have h3 : (act F (-1) a).2.2 ≤ J.M*(tailCost k*R^(2*k+1)+W) := by
    apply h2.trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold tailCost; linarith only [hx',he',hw]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,h3⟩
  · have h4 := pow_le_pow_left₀ (abs_nonneg _) hx (2*k)
    rw [mul_pow] at h4
    have h5 : 5^(2*k) ≤ tailCost k := by
      unfold tailCost; rw [pow_succ (5:ℝ)]
      linarith [show 0 ≤ (5:ℝ)^(2*k) by positivity,show 0 ≤ (256:ℝ)^(k+1) by positivity]
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (add_le_add (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))) hw) hp.le)) h1
  · exact h3.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hR (Nat.le_succ _))
        (tailCost_pos k).le) le_rfl) hp.le)

theorem Room.minus_info (hr : LocalScale J R) (hK : 0 < K)
    (ha : U.Fits a (4*R)) (hx : a.1 = R/16) (hy : |a.2.1| ≤ R^2/1000000)
    (hz : |a.2.2| ≤ K*R^(2*k+1)) (hz' : K*R^(2*k+1) ≤ R^2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 4*R) :
    let b := U.run (-1) a t
    b.1 = R/16-t ∧
    |b.2.1-a.2.1+lead J (-1)/2*(b.1^2-a.1^2)| ≤ R^2/100000 ∧
    |b.2.2| ≤ jumpCost J.M K k*R^(2*k+1) ∧
    b.2.2-a.2.2 ≤ (4*J.M*(tailCost k+jumpCost J.M K k)*R)*R^(2*k+1) := by
  let b := U.run (-1) a t
  let s : Leg F (-1) a b := ha.leg left_pc ht ht'
  let w := s.trip (C := End) (Or.inl rfl)
  have hR := hr.pos
  have hm := J.Mpos
  have hc := tailCost_pos k
  have hj := jumpCost_pos hm hK k
  have hw : w.time = t := by change t+0=t; simp
  have hx' : |a.1| ≤ R := by rw [hx,abs_of_pos (by positivity)]; linarith
  have hh := rough hr w end_pc ha hx' (by linarith [sq_nonneg R]) (hz.trans hz') (hw.le.trans ht')
  have hs : s.On (fun q => ‖q‖ ≤ J.r ∧ |q.1| ≤ 5*R ∧
      |q.2.1|+|q.2.2| ≤ 256*R^2 ∧ FirstOrder J R q) := hh.1
  have he := J.first_increment (s := s) (Or.inl rfl) (hs.imp (fun _ h => h.1))
      (hs.imp (fun _ h => h.2.2.2))
  have htime : s.h ≤ 4*R := ht'
  change b.1 = _ ∧ _
  refine ⟨by unfold b; rw [ha.end_x left_pc ht ht',hx]; ring,?_,?_⟩
  · rw [abs_le] at he ⊢
    constructor <;> linarith only [he,mul_le_mul_of_nonneg_left htime hR.le,sq_nonneg R]
  obtain ⟨W,hW,hmax⟩ := w.max (show Continuous (fun q : State => |q.2.2|) by fun_prop)
  have hw0 : 0 ≤ W := (abs_nonneg _).trans hW.left
  have hsW : s.On (fun q => |q.2.2| ≤ W) := hW.1
  have hm' (l : ℝ) (hl : l ∈ Icc 0 s.h) := J.inactive hR hr.one (hs l hl).1 (hs l hl).2.1
    (show |(s.g l).2.1| ≤ 256*R^2 by linarith [(hs l hl).2.2.1,abs_nonneg (s.g l).2.2]) (hsW _ hl)
  have hsw := Leg.z_bound (s := s) (D := J.M*(tailCost k*R^(2*k)+W)) (fun l hl => (hm' l hl).1)
  have H : W ≤ jumpCost J.M K k*R^(2*k+1) := by
    have hsw' := hsw.imp (Q := fun q => |q.2.2| ≤ J.M*(tailCost k*R^(2*k)+W)*s.h+K*R^(2*k+1))
      (fun q h => (abs_triangle _ a.2.2).trans (add_le_add h hz))
    have h1 := hmax _ ⟨hsw',hsw'.right⟩
    have h2 := mul_le_mul_of_nonneg_left htime (show 0 ≤ J.M*(tailCost k*R^(2*k)+W) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hr.control hw0
    rw [pow_succ R] at h1 ⊢
    unfold jumpCost
    linarith only [h1,h2,h3,hw0]
  refine ⟨hW.right.trans H,?_⟩
  obtain ⟨l,hl,hl'⟩ := mvt s.pos s.cont.snd.snd
    (d := fun t => (act F (-1) (s.g t)).2.2) s.dz
  change (s.g s.h).2.2-(s.g 0).2.2 = (act F (-1) (s.g l)).2.2*(s.h-0) at hl'
  rw [s.finish,s.start,sub_zero] at hl'
  rw [hl']
  have hh' := (hm' _ (Ioo_subset_Icc_self hl)).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl H) hm.le)
  have h4 := mul_le_mul hh' htime s.pos.le (by positivity)
  exact h4.trans (by ring_nf; exact le_rfl)

theorem Room.jump (i : Kind) (hr : LocalScale J R) (hK : 0 < K)
    (ha : U.Fits a (4*R)) (hx : a.1 = R/16) (hy : |a.2.1| ≤ R^2/1000000)
    (hz : |a.2.2| ≤ K*R^(2*k+1)) (hz' : K*R^(2*k+1) ≤ R^2) :
    ∃ (b : State) (w : Trip F i.allows a b), w.time ≤ 4*R ∧ w.len = 1 ∧
      -R ≤ b.1 ∧ b.1 < 0 ∧ b.2.1 = 0 ∧ |b.2.2| ≤ jumpCost J.M K k*R^(2*k+1) ∧
      b.2.2-a.2.2 ≤ (4*J.M*(tailCost k+jumpCost J.M K k)*R)*R^(2*k+1) := by
  have hR := hr.pos
  let l := R/16+R/32
  let r := R/16+R
  let f := fun t => (U.run (-1) a t).2.1
  have hl : 0 < l := by unfold l; positivity
  have hlr : l ≤ r := by unfold l r; linarith
  have he : r ≤ 4*R := by unfold r; linarith
  have hc : ContinuousOn f (Icc l r) :=
    (U.continuous_run left_pc (a := fun _ => a) continuousOn_const
      (t := fun s => s) continuousOn_id (A := Icc l r)
      (fun _ h => ⟨hl.le.trans h.1,ha.mono (h.2.trans he)⟩)).snd.fst
  have hm := mul_le_mul_of_nonneg_right (lead_bounds J).1 (sq_nonneg R)
  have hsq := sq_pos_of_pos hR
  have h1 : 0 ≤ f l := by
    obtain ⟨h1,h2,_⟩ := minus_info hr hK ha hx hy hz hz' hl (hlr.trans he)
    rw [h1,hx,abs_le] at h2
    unfold f; unfold l at *
    linarith only [h2.1,hm,hsq,(abs_le.mp hy).1]
  have h2 : f r ≤ 0 := by
    obtain ⟨h1,h2,_⟩ := minus_info hr hK ha hx hy hz hz' (hl.trans_le hlr) he
    rw [h1,hx,abs_le] at h2
    unfold f; unfold r at *
    linarith only [h2.2,hm,hsq,(abs_le.mp hy).2]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hlr hc (show (0:ℝ) ∈ Icc (f r) (f l) from ⟨h2,h1⟩)
  have ht0 := hl.trans_le ht.1
  have ht1 := ht.2.trans he
  obtain ⟨h1,_,h3,h4⟩ := minus_info hr hK ha hx hy hz hz' ht0 ht1
  refine ⟨_,(ha.leg left_pc ht0 ht1).trip i.left,by change t+0 ≤ _; simpa using ht1,
    rfl,?_,?_,ht',h3,h4⟩
  · rw [h1]; unfold r at ht; linarith [ht.2]
  · rw [h1]; unfold l at ht; linarith [ht.1]

end Switching.Two
