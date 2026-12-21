module
public import MCSSStatementBase

public import TwoLift

@[expose] public section

/-! The three final controls are +, −, +. The parameters h and d set the
two turning coordinates. The third duration fixes the final x exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {h r x y d : ℝ}
namespace Closing

def lastPoint (U : Room J) (a : State) (h d x : ℝ) :=
  U.run 1 (U.run (-1) (U.run 1 a h) (h+d)) (d+x)

theorem Good.fit_three (ha : Good U a h) (hd : d ∈ Icc (h/2) (2*h)) (hx : |x| ≤ h/4) :
    U.Fits a h ∧ U.Fits (U.run 1 a h) (h+d) ∧
    U.Fits (U.run (-1) (U.run 1 a h) (h+d)) (d+x) ∧
    0 < h+d ∧ 0 < d+x ∧ h+(h+d+(d+x+0)) ≤ 8*h := by
  obtain ⟨hd1,hd2⟩ := hd
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  have hp := ha.pos
  have hs := ha.fits.after right_pc hp (s := 7*h) (by positivity) (by linarith)
  exact ⟨ha.fits.mono (by linarith),hs.mono (by linarith),
    hs.after left_pc (by linarith) (by linarith) (by linarith),
    by linarith,by linarith,by linarith⟩

theorem horizontal {q : State} (ha : Good U a h) (hx : |x| ≤ h/4)
    (s : Leg F 1 a b) (t : Leg F (-1) b c) (v : Leg F 1 c q)
    (hs : s.h = h) (ht : t.h = h+d) (hv : v.h = d+x)
    (hs' : s.On (Near J h)) (ht' : t.On (Near J h)) (hv' : v.On (Near J h))
    (htime : s.h+(t.h+(v.h+0)) ≤ 8*h) :
    q.1 = x ∧ (d = h/2 → h^2/16 < q.2.1) ∧ (d = 2*h → q.2.1 < -(h^2/16)) := by
  have hx1 := hs'.imp fun _ H => H.local_data
  have hx2 := ht'.imp fun _ H => H.local_data
  have hx3 := hv'.imp fun _ H => H.local_data
  have hb : b.1 = h := by rw [J.ray_end right_pc hx1,ha.x0,hs]; ring
  have hc : c.1 = -d := by rw [J.ray_end left_pc hx2,hb,ht]; ring
  have hq : q.1 = x := by rw [J.ray_end right_pc hx3,hc,hv]; ring
  have he1 := J.first_increment (Or.inr rfl) hx1 (hs'.imp fun _ H => H.leading)
  have he2 := J.first_increment (Or.inl rfl) hx2 (ht'.imp fun _ H => H.leading)
  have he3 := J.first_increment (Or.inr rfl) hx3 (hv'.imp fun _ H => H.leading)
  rw [ha.x0,hb,abs_le] at he1
  rw [hb,hc,abs_le] at he2
  rw [hc,hq,abs_le] at he3
  have hp := ha.pos
  obtain ⟨_,_,hmin,hmax,_,hB⟩ := lead_bounds J
  have hdif : 1/2 ≤ lead J (-1) + lead J 1 := by
    have hv0 := (J.localv 0 (by simpa using J.pos.le)).2.1
    unfold lead
    linarith only [mul_le_mul hB hv0 (by norm_num) (by linarith)]
  have hd' := mul_le_mul_of_nonneg_right hdif (sq_nonneg h)
  have hm := mul_le_mul_of_nonneg_right htime hp.le
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  have hp' := sq_pos_of_pos hp
  have ha' := abs_le.mp ha.e0
  refine ⟨hq,?_,?_⟩
  · rintro rfl
    linarith only [hd',hm,hx',hp',ha'.1,he1.1,he2.1,he3.1,
      mul_le_mul_of_nonneg_right hmin (sq_nonneg x)]
  · rintro rfl
    linarith only [hd',hm,hp',ha'.2,he1.2,he2.2,he3.2,
      mul_le_mul_of_nonneg_right hmax (sq_nonneg x),sq_nonneg x]

theorem Good.finish (ha : Good U a h) (i : Kind) (hd : d ∈ Icc (h/2) (2*h))
    (hx : |x| ≤ h/4) :
    let q := lastPoint U a h d x
    (∃ w : Trip F i.allows a q, w.labels = [1,-1,1] ∧ w.time ≤ 8*h) ∧
    q.1 = x ∧ (d = h/2 → h^2/16 < q.2.1) ∧ (d = 2*h → q.2.1 < -(h^2/16)) ∧
    h^5/50000000 - 48*J.M*h*|a.2.2| ≤ q.2.2-a.2.2 ∧
    q.2.2-a.2.2 ≤ cost J.M*h^5+48*J.M*h*|a.2.2| := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ha.fit_three hd hx
  let s := h1.leg right_pc ha.pos le_rfl
  let t := h2.leg left_pc h4 le_rfl
  let v := h3.leg right_pc h5 le_rfl
  let u := Trip.cons i.left t (Trip.cons i.right v (.nil _))
  let w := Trip.cons i.right s u
  have hn := ha.near w i.pc h6
  simp only [w,u,Trip.On] at hn
  obtain ⟨hx',hlo,hhi⟩ := horizontal ha hx s t v rfl rfl rfl hn.1 hn.2.1 hn.2.2.1 h6
  exact ⟨⟨w,rfl,h6⟩,hx',hlo,hhi,ha.lift (s := s) rfl u i.pc i.right h6⟩

theorem continuous_last {X : Type*} [TopologicalSpace X] {S : Set X}
    {H D : X → ℝ} (hh : ContinuousOn H S) (hd : ContinuousOn D S)
    (hg : ∀ z ∈ S, Good U a (H z) ∧ D z ∈ Icc (H z/2) (2*H z) ∧ |x| ≤ H z/4) :
    ContinuousOn (fun z => lastPoint U a (H z) (D z) x) S := by
  have hs (z) (hz : z ∈ S) := (hg z hz).1.fit_three (hg z hz).2.1 (hg z hz).2.2
  have h1 := U.continuous_run right_pc (a := fun _ => a) continuousOn_const hh
    (fun z hz => ⟨(hg z hz).1.pos.le,(hs z hz).1⟩)
  have h2 := U.continuous_run left_pc h1 (hh.add hd)
    (fun z hz => ⟨(hs z hz).2.2.2.1.le,(hs z hz).2.1⟩)
  exact U.continuous_run right_pc h2 (hd.add continuousOn_const)
    (fun z hz => ⟨(hs z hz).2.2.2.2.1.le,(hs z hz).2.2.1⟩)

end Closing

end Switching.Two
