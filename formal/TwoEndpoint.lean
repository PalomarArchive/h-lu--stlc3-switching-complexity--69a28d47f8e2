module
public import MCSSStatementBase

public import TwoTrack

@[expose] public section

/-! A cell implemented only by the two endpoints. Its two positive times
balance the leading horizontal derivative evaluated at the left node. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J}

theorem Room.end_tracks {s : Leg F 1 a b} {v : Leg F (-1) b c} {d R : ℝ}
    (ha : U.Fits a (4*d)) (hx : |a.1| ≤ R) (hr : R ≤ U.d)
    (ht : s.h+v.h ≤ 4*d)
    (he : (J.v a.1-1)*s.h+(J.v a.1-(-1))*v.h=0) :
    Tracks (Trip.cons (C := End) (Or.inr rfl) s (v.trip (Or.inl rfl)))
      U.L (4*U.L*d) (24*R*d) := by
  let w : Trip F End a c := .cons (Or.inr rfl) s (v.trip (Or.inl rfl))
  have hw : w.time = s.h + v.h := by simp [w,Leg.trip,Trip.time]
  have hh : w.time ≤ 4*d := hw.le.trans ht
  have hj := ha.stays w end_pc hh
  have hs : s.On (fun q => ‖q‖ ≤ U.d) := hj.1
  have hv : v.On (fun q => ‖q‖ ≤ U.d) := hj.2.1
  have hsj := hs.imp (fun _ h => h.trans U.data)
  have hvj := hv.imp (fun _ h => h.trans U.data)
  have hxj := (hx.trans hr).trans U.data
  have hbb := (J.localB _ hxj).2
  have hvv := (J.localv _ hxj).2
  have hR0 := (abs_nonneg _).trans hx
  have hdp : 0 < d := by linarith [s.pos,v.pos]
  let D := fun u => a.1 * J.B a.1 * (J.v a.1-u)
  have hD (u : ℝ) (hu : PC u) : |D u| ≤ 6*R := by
    unfold D
    rw [abs_mul,abs_mul,abs_of_pos (by linarith [hbb.1] : 0 < J.B a.1)]
    have he : |J.v a.1-u| ≤ 2 := abs_le.mpr
      ⟨by linarith [hu.1,hu.2,hvv.1],by linarith [hu.1,hu.2,hvv.2]⟩
    calc
      _ ≤ R*3*2 := mul_le_mul (mul_le_mul hx hbb.2 (by linarith [hbb.1]) hR0) he
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  intro E W hw'
  change w.On (Tube E W) at hw'
  have h1 : s.On (Tube E W) := hw'.1
  have h2 : v.On (Tube E W) := hw'.2.1
  let A := U.L*(E+W)+4*U.L*d
  have hl := U.Lpos
  have hE := h1.left.e
  have hW := h1.left.w
  have hA : 0 ≤ A := by unfold A; positivity
  have hs' : s.On (fun q => |(act F 1 q).2.1-D 1| ≤ A) := by
    intro t ht'
    have hd : |(s.g t).1-a.1| ≤ 4*d := by
      rw [J.ray right_pc hsj ht',add_sub_cancel_left,one_mul,abs_of_nonneg ht'.1]
      linarith [ht'.2,v.pos]
    exact (U.drive_error right_pc (hx.trans hr) (hs t ht') hd (h1 t ht')).trans
      (by unfold A; linarith)
  have hv' : v.On (fun q => |(act F (-1) q).2.1-D (-1)| ≤ A) := by
    intro t ht'
    have hd : |(v.g t).1-a.1| ≤ 4*d := by
      rw [J.ray left_pc hvj ht',J.ray_end right_pc hsj,abs_le]
      constructor <;> linarith [ht'.1,ht'.2,s.pos]
    exact (U.drive_error left_pc (hx.trans hr) (hv t ht') hd (h2 t ht')).trans
      (by unfold A; linarith)
  have hbal : D 1*s.h + D (-1)*v.h = 0 := by
    unfold D
    linarith only [congrArg (fun z => a.1*J.B a.1*z) he]
  change |c.2.1-a.2.1| ≤ A*w.time ∧ w.On (fun q => |q.2.1-a.2.1| ≤ A*w.time+24*R*d)
  rw [hw]
  constructor
  · have h3 := abs_le.mp (Leg.e_end hs')
    have h4 := abs_le.mp (Leg.e_end hv')
    rw [abs_le]
    constructor <;> linarith only [h3,h4,hbal]
  · have h3 := (Leg.e_swing hs').imp
      (Q := fun q => |q.2.1-a.2.1| ≤ (A+6*R)*s.h) (fun _ h => h.trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hD _ right_pc)) s.pos.le))
    have h4 := (Leg.e_swing hv').imp
      (Q := fun q => |q.2.1-b.2.1| ≤ (A+6*R)*v.h) (fun _ h => h.trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hD _ left_pc)) v.pos.le))
    have hm := mul_le_mul_of_nonneg_left ht hR0
    have h5 := h4.imp (Q := fun q => |q.2.1-a.2.1| ≤ A*(s.h+v.h)+24*R*d) fun q h =>
      (abs_sub_le _ b.2.1 _).trans (by linarith only [hm,h,h3.right])
    exact ⟨h3.imp (fun _ h => by linarith only [h,hm,mul_nonneg hA v.pos.le,mul_nonneg hR0 v.pos.le]), h5,h5.right⟩

theorem Room.end_cell {x y R : ℝ} (h : x < y) (hx : |x| ≤ R) (hR : R ≤ U.d) (ha : a.1 = x)
    (hf : U.Fits a (4*(y-x))) :
    ∃ (b : State) (w : Trip F End a b), b.1 = y ∧ w.time ≤ 4*(y-x) ∧ w.len ≤ 2 ∧
      Tracks w U.L (4*U.L*(y-x)) (24*R*(y-x)) := by
  have hxj := (hx.trans hR).trans U.data
  obtain ⟨hv₁,hv₂⟩ := (J.localv _ hxj).2
  have hp : 0 < J.v x := by linarith
  let t := (y-x)/(J.v x)
  have ht : 0 < t := div_pos (sub_pos.mpr h) hp
  have ht' : t ≤ 4*(y-x) := (div_le_iff₀ hp).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hv₁ (sub_nonneg.mpr h.le)])
  let l := (1+J.v x)*t/2
  let r := (1-J.v x)*t/2
  have hl : 0 < l := by unfold l; positivity
  have hr : 0 < r := by
    have : 0 < 1-J.v x := by linarith
    unfold r; positivity
  have hlr : l+r = t := by unfold l r; ring
  have hbalance : (J.v a.1-1)*l+(J.v a.1-(-1))*r=0 := by rw [ha]; unfold l r; ring
  have h₁ : l ≤ 4*(y-x) := by linarith
  let s := hf.leg right_pc hl h₁
  have ha' := hf.after right_pc hl hr.le (hlr.le.trans ht')
  let v := ha'.leg left_pc hr le_rfl
  have he : (U.run (-1) (U.run 1 a l) r).1 = y := by
    rw [ha'.end_x left_pc hr le_rfl,hf.end_x right_pc hl h₁,ha]
    unfold r l
    linarith only [show J.v x*t = y-x from mul_div_cancel₀ _ hp.ne']
  refine ⟨_,.cons (Or.inr rfl) s (v.trip (Or.inl rfl)),he,?_,le_rfl,
    end_tracks hf (ha.symm ▸ hx) hR (hlr.le.trans ht') hbalance⟩
  change l+(r+0) ≤ 4*(y-x)
  linarith

end Switching.Two
