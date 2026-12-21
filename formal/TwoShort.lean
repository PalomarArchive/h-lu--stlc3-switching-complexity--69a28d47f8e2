module
public import MCSSStatementBase

public import TwoArm

@[expose] public section

/-! Estimates on short trips of length at most 4R. The quadratic leading
horizontal term is independent of the very small vertical displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {R : ℝ}

def lead (J : Shape F k) (u : ℝ) := J.B 0*(J.v 0-u)

def FirstOrder (J : Shape F k) (R : ℝ) (q : State) : Prop :=
  ∀ u, End u → |(act F u q).2.1 - lead J u * q.1| ≤ R/1000000

structure LocalScale (J : Shape F k) (R : ℝ) : Prop where
  pos : 0 < R
  one : R ≤ 1
  tiny : 256*J.M*R ≤ 1/2000000
  power : (5*R)^(2*k) ≤ R^2
  lead_ok : ∀ x : ℝ, |x| ≤ 5*R → ∀ u : ℝ, End u →
    |J.B x*(J.v x-u)-Two.lead J u| ≤ 1/10000000

theorem local_small (J : Shape F k) : ∀ᶠ R in 𝓝[>] 0, LocalScale J R := by
  have h0 : |(0:ℝ)| ≤ J.r := by simpa using J.pos.le
  have h (u : ℝ) : ∀ᶠ x in 𝓝 (0:ℝ), |J.B x*(J.v x-u)-lead J u| < 1/10000000 := by
    have hh := (((J.localB 0 h0).1.mul ((J.localv 0 h0).1.sub (continuousAt_const (y := u)))).sub
      (continuousAt_const (y := lead J u))).abs
    exact hh.eventually (gt_mem_nhds (by norm_num [lead]))
  obtain ⟨d,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (h (-1)) (h 1))
  have hk := J.order
  filter_upwards [small_pos,small_lt (by norm_num : (0:ℝ)<1),
      small_mul (256*J.M) (by norm_num : (0:ℝ)<1/2000000),small_mul 5 hd,
      small_pow (5^(2*k)) (by norm_num : (0:ℝ)<1) (by omega : 2 < 2*k)]
      with R hr hr' ht hl hp
  refine ⟨hr,hr'.le,ht.le,by rw [mul_pow]; simpa using hp,?_⟩
  intro x hx u hu
  have he := hb (show x ∈ closedBall (0:ℝ) d by simpa using hx.trans hl.le)
  rcases hu with rfl|rfl
  · exact he.1.le
  · exact he.2.le

theorem LocalScale.control (hr : LocalScale J R) : J.M*(4*R) ≤ 1/16 := by
  linarith [hr.tiny]

theorem LocalScale.horizontal (hr : LocalScale J R) (hs : ‖a‖ ≤ J.r)
    (hx : |a.1| ≤ 5*R) (he : |a.2.1|+|a.2.2| ≤ 256*R^2) :
    FirstOrder J R a := by
  intro u hu
  have h := J.horiz _ (end_pc hu) _ hs
  have h1 : |(act F u a).2.1 - a.1*J.B a.1*(J.v a.1-u)| ≤ R/2000000 := by
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_left he J.Mpos.le,
      mul_le_mul_of_nonneg_right hr.tiny hr.pos.le]
  refine (abs_sub_le _ (a.1*J.B a.1*(J.v a.1-u)) _).trans ((add_le_add h1 (show _ ≤ R/2000000 from ?_)).trans ?_)
  · rw [show a.1*J.B a.1*(J.v a.1-u)-lead J u*a.1 =
       a.1*(J.B a.1*(J.v a.1-u)-lead J u) by ring,abs_mul]
    linarith only [mul_le_mul hx (hr.lead_ok _ hx _ hu) (abs_nonneg _)
      (show 0 ≤ 5*R by linarith [hr.pos])]
  · linarith

theorem Room.rough (hr : LocalScale J R) (w : Trip F C a b)
    (hc : ∀ {u}, C u → PC u) (ha : U.Fits a (4*R))
    (hx : |a.1| ≤ R) (hy : |a.2.1| ≤ R^2) (hz : |a.2.2| ≤ R^2)
    (ht : w.time ≤ 4*R) :
    w.On (fun q => ‖q‖ ≤ J.r ∧ |q.1| ≤ 5*R ∧
      |q.2.1|+|q.2.2| ≤ 256*R^2 ∧ FirstOrder J R q) := by
  have hd := ha.stays w hc ht
  have hs := hd.imp (fun _ h => h.trans U.data)
  have h1 := hd.imp (fun _ h => h.trans U.one)
  have h2 : w.On (fun q => |q.1| ≤ 5*R) :=
    (J.radius w hc hs).imp fun _ h => by linarith
  obtain ⟨E,W,he,he1,hw,_,htube,hemax,hwmax⟩ := w.two_max h1
  have h3 := J.e_swing w hc hs h2 htube
  have h4 := J.z_swing w hc hs h1 h2 htube
  have hm := (mul_le_mul_of_nonneg_left ht J.Mpos.le).trans hr.control
  have hR := hr.pos
  have hE : E ≤ 121*R^2+(E+W)/16 := hemax _ (h3.imp fun q h => by
    apply (abs_triangle _ a.2.1).trans
    linarith only [hy,h,mul_le_mul_of_nonneg_right hm (add_nonneg he hw),
      mul_le_mul_of_nonneg_left ht hR.le])
  have hW : W ≤ R^2+(2*E+2*R^2+W)/16 := hwmax _ (h4.imp fun q h => by
    apply (abs_triangle _ a.2.2).trans
    linarith only [hz,h,mul_le_of_le_one_right he he1,hr.power,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*E^2+2*(5*R)^(2*k)+W by positivity)])
  have h5 : E+W ≤ 256*R^2 := by linarith [sq_nonneg R]
  exact ((hs.and h2).and htube).imp (fun q h => by
    have h6 := (add_le_add h.2.1 h.2.2).trans h5
    exact ⟨h.1.1,h.1.2,h6,hr.horizontal h.1.1 h.1.2 h6⟩)

theorem Shape.first_increment {s : Leg F u a b} (J : Shape F k)
    (hu : End u) (hs : s.On (fun q => ‖q‖ ≤ J.r)) (hh : s.On (FirstOrder J R)) :
    |b.2.1-a.2.1 - lead J u*u/2*(b.1^2-a.1^2)| ≤ R/1000000*s.h := by
  let f := fun t => (s.g t).2.1 - lead J u*u/2*(s.g t).1^2
  let d := fun t => (act F u (s.g t)).2.1 - lead J u*(s.g t).1
  have cf : ContinuousOn f (Icc 0 s.h) := by
    have := s.cont
    unfold f; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo 0 s.h) : HasDerivAt f (d t) t := by
    have hx := s.dx _ ht
    rw [J.dx _ (end_pc hu) _ (hs _ (Ioo_subset_Icc_self ht))] at hx
    convert (s.dy _ ht).sub ((hx.fun_pow 2).const_mul (lead J u*u/2)) using 1
    unfold d
    rcases hu with rfl|rfl <;> norm_num <;> ring
  have H := mvtAbs s.pos.le cf df (L := R/1000000)
    (fun t ht => hh t (Ioo_subset_Icc_self ht) u hu)
  simp only [f,s.finish,s.start,sub_zero] at H
  convert H using 2
  ring

end Switching.Two
