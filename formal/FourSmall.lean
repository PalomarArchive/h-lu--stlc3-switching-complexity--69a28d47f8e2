module
public import MCSSStatementBase

public import FourEvenLower

@[expose] public section

/-! The small budgets use their own geometric obstructions. At most two
pieces miss arbitrarily small nonzero points of the x-axis. Three pieces
returning to the vertical axis yield one or two triangular excursions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

theorem pair_y {i j : Bool} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : sgn i*a+sgn j*b = 0) :
    b = a ∧ yGain i 0 a + yGain j (sgn i*a) b = 32*a^5 := by
  cases i <;> cases j <;> norm_num [sgn,yGain] at hy ⊢ <;> try linarith
  all_goals have : b = a := by linarith
  all_goals subst b; constructor <;> ring

theorem pair_x {i j : Bool} {a : ℝ} (ha : 0 < a)
    (hx : sgn i*a+sgn j*a = x) (hp : 0 < x) :
    x = 2*a ∧ xCost i 0 a + xCost j (sgn i*a) a = 32*a^3 := by
  cases i <;> cases j <;> norm_num [sgn,xCost] at hx ⊢ <;> try linarith
  exact ⟨by linarith,by ring⟩

theorem two_miss (hp : 0 < x) (hx : x < 1) : (x,0,0) ∉ reach T 1 := by
  rintro ⟨w,hne,hw,hn,_,hc⟩
  obtain ⟨hx',hy,hz⟩ := endpoint ((chain_iff hw _ _).mp hc)
  match w with
  | [] => exact hne rfl
  | [d] =>
    have hd := (positive_cons.mp hw).1
    have h : |Y [d] 0| = d.2 := by simp [Y,sy,abs_mul,abs_of_pos hd]
    rw [hy] at h
    exact hd.ne (by simpa using h)
  | [d,e] =>
    obtain ⟨hd,he⟩ := positive_cons.mp hw
    simp only [X,Y,cost,gain,zero_add,add_zero,sx,sy] at hx' hy hz
    obtain ⟨heq,hg⟩ := pair_y hd (positive_cons.mp he).1 hy
    rw [heq] at hx'
    obtain ⟨hh,hu⟩ := pair_x hd hx' hp
    rw [heq,hu] at hz
    rw [heq] at hg
    rw [hg] at hz
    have h1 : 0 < 1-d.2^2 := by nlinarith
    linarith only [hz,mul_pos (pow_pos hd 3) h1]
  | _::_::_::_ => simp only [List.length_cons] at hn; omega

theorem no_two : (0:State) ∉ interior (reach T 1) := by
  intro h
  obtain ⟨r,hr,hb⟩ := interior_ball h
  let a := min r 1/2
  have hp : 0 < a := by unfold a; positivity
  have ha : a < 1 := by unfold a; linarith [min_le_right r 1]
  have har : a < r := by unfold a; linarith [min_le_left r 1]
  exact two_miss (T := T) hp ha (hb (by
    change a^2+(0:ℝ)^2+0^2 < r^2
    nlinarith))

theorem triple_x {i j k : Bool} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : sgn i*a+sgn j*b+sgn k*c = 0) :
    xCost i 0 a+xCost j (sgn i*a) b+xCost k (sgn i*a+sgn j*b) c =
      if b=a+c then (2*a)^3+(2*c)^3 else (a+b+c)^3 := by
  cases i <;> cases j <;> cases k <;> norm_num [sgn,xCost] at hx ⊢ <;> split <;>
    try linarith
  all_goals first
    | have : a = b+c := by linarith
      rw [this]; ring
    | have : c = a+b := by linarith
      rw [this]; ring
    | have : b = a+c := by linarith
      first | contradiction | (rw [this]; ring)

theorem triple_y {i j k : Bool} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hy : sgn i*a+sgn j*(a+c)+sgn k*c = 0) :
    yGain i 0 a+yGain j (sgn i*a) (a+c)+yGain k (sgn i*a+sgn j*(a+c)) c =
      (2*a)^5+(2*c)^5 := by
  cases i <;> cases j <;> cases k <;> norm_num [sgn,yGain] at hy ⊢ <;> linarith

theorem short_cube (hh : 0 < h) (ht : h ≤ 1) : h^5 ≤ h^3 :=
  pow_le_pow_of_le_one hh.le ht (by decide)

theorem two_negative (hz : z < 0) (hr : (0,0,z) ∈ reach T 2) : 1 < T := by
  obtain ⟨w,hne,hw,hn,ht,hc⟩ := hr
  by_cases h : w.length ≤ 2
  · simpa using negative_requires_many (T := T) (N := 1) hz ⟨w,hne,hw,h,ht,hc⟩
  obtain ⟨hx,hy,he⟩ := endpoint ((chain_iff hw _ _).mp hc)
  have hh := gain_le hw hy
  have hp := duration_pos hw hne
  by_contra! hT
  have hs := short_cube hp (ht.le.trans hT)
  have hneg : cost w 0 < gain w 0 := sub_neg.mp (he.trans_lt hz)
  match w with
  | [d,e,f] =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    obtain ⟨he,hw⟩ := positive_cons.mp hw
    have hf := (positive_cons.mp hw).1
    simp only [X,Y,zero_add,sx,sy] at hx hy
    have hc' := triple_x hd he hf hx
    by_cases hb : e.2 = d.2+f.2
    · rw [ite_eq_left hb] at hc'
      rw [hb] at hy
      have hg := triple_y hd hf hy
      simp only [cost,gain,sx,sy,zero_add,add_zero] at hneg
      simp only [duration,add_zero] at ht
      rw [hb] at hneg hc'
      linarith only [hc',hneg,hg,short_cube (show 0 < 2*d.2 by positivity) (by linarith),
        short_cube (show 0 < 2*f.2 by positivity) (by linarith)]
    rw [ite_eq_right hb] at hc'
    have hh' := hneg.trans_le (hh.trans hs)
    simp only [cost,duration,sx,zero_add,add_zero,← add_assoc] at hh'
    linarith only [hh',hc']
  | [] | [_] | [_,_] | _::_::_::_::_ => simp only [List.length_nil,List.length_cons] at hn h; omega

theorem at_least_two (hi : (0:State) ∈ interior (reach T N)) : 2 ≤ N := by
  by_contra! h
  exact no_two (interior_mono (reach_mono (by omega : N ≤ 1)) hi)

end Switching.Four
