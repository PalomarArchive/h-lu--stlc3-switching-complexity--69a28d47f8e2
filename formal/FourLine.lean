module
public import MCSSStatementBase

public import FourLedger

@[expose] public section

/-! A scalar y-path can be split at a zero inside a piece. The local
cap estimates below reuse the private polynomial estimates of SwitchLower,
here independently of the x-motion and allowing zero subinterval lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

private def cap (T t : ℝ) : ℝ :=
  if t ≤ T/2 then 16*t^5 else T^5 - 16*(T-t)^5

private lemma gain_left (b : Bool) {y h a : ℝ} (hh : 0 ≤ h) (hy : |y| ≤ a) :
    yGain b y h ≤ 16*(a+h)^5 - 16*a^5 := by
  have H (n : ℕ) : (sgn b * y)^n ≤ a^n := by
    calc
      _ ≤ |(sgn b * y)^n| := le_abs_self _
      _ = |y|^n := by rw [abs_pow, abs_mul, abs_sgn, one_mul]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hy n
  have eq : yGain b y h = 16*((sgn b * y+h)^5 - (sgn b * y)^5) := by
    cases b <;> simp [yGain, sgn]
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right (H 4) hh,
    mul_le_mul_of_nonneg_right (H 3) (pow_nonneg hh 2),
    mul_le_mul_of_nonneg_right (H 2) (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right (H 1) (pow_nonneg hh 4)]

private lemma gain_right (b : Bool) {y h a : ℝ} (hh : 0 ≤ h)
    (hy : |y + sgn b * h| ≤ a) :
    yGain b y h ≤ 16*(a+h)^5 - 16*a^5 := by
  have eq : yGain b y h = yGain (!b) (y + sgn b * h) h := by
    cases b <;> simp [yGain, sgn]
    all_goals ring
  rw [eq]
  exact gain_left _ hh hy

private lemma cap_bound (b : Bool) {y h a T : ℝ} (hh : 0 ≤ h)
    (hl : |y| ≤ a) (hr : |y + sgn b * h| ≤ T - (a+h)) :
    yGain b y h ≤ cap T (a+h) - cap T a := by
  by_cases ha : a ≤ T/2
  · by_cases he : a+h ≤ T/2
    · simpa only [cap, ite_eq_left ha, ite_eq_left he] using gain_left b hh hl
    · rw [cap, ite_eq_right he, cap, ite_eq_left ha]
      let l := T/2-a
      have h1 := gain_left b (show 0 ≤ l by unfold l; linarith) hl
      have h2 := gain_right b (y := y+sgn b*l) (h := h-l) (a := T-(a+h))
        (by unfold l; linarith) (by
          convert hr using 2
          ring)
      have eq : yGain b y h = yGain b y l + yGain b (y+sgn b*l) (h-l) := by
        unfold yGain
        ring
      rw [eq]
      unfold l at *
      linarith only [h1,h2]
  · have he : ¬ a+h ≤ T/2 := by linarith
    rw [cap, ite_eq_right he, cap, ite_eq_right ha]
    linarith only [gain_right b hh hr]


inductive Line : ℝ → ℝ → ℝ → ℝ → Prop
  | nil (y : ℝ) : Line y y 0 0
  | cons {y z t h g : ℝ} (b : Bool) (hh : 0 ≤ h)
      (tail : Line (y+sgn b*h) z t g) : Line y z (h+t) (yGain b y h+g)

namespace Line
variable {a b c g v : ℝ}

theorem step (i : Bool) (y : ℝ) (hh : 0 ≤ h) :
    Line y (y+sgn i*h) h (yGain i y h) := by
  simpa only [add_zero] using cons (y := y) i hh (nil (y+sgn i*h))

theorem append (h1 : Line a b t g) (h2 : Line b c u v) :
    Line a c (t+u) (g+v) := by
  induction h1 with
  | nil => simpa using h2
  | cons i hi _ ih =>
    rw [add_assoc,add_assoc]
    exact cons i hi (ih h2)

theorem of_word (hw : Positive w) (y : ℝ) : Line y (Y w y) (duration w) (gain w y) := by
  induction w generalizing y with
  | nil => exact nil _
  | cons d w ih =>
    obtain ⟨hh,hw⟩ := positive_cons.mp hw
    exact cons d.1.2 hh.le (ih hw _)

theorem bound (H : Line a b t g) : |b-a| ≤ t := by
  induction H with
  | nil => simp
  | @cons y z t h v i hh _ ih =>
    refine (abs_sub_le _ (y+sgn i*h) _).trans ?_
    rw [add_sub_cancel_left,abs_mul,abs_sgn,one_mul,abs_of_nonneg hh,add_comm]
    exact add_le_add le_rfl ih

private theorem lower_cap (H : Line a 0 t g) (ha : |a| ≤ r) (ht : r+t=T) :
    g ≤ cap T T - cap T r := by
  generalize hz : (0:ℝ) = b at H
  induction H generalizing r with
  | nil => simp only [add_zero] at ht; simp [ht]
  | @cons y z u h v i hh H ih =>
    have he := H.bound
    rw [← hz,zero_sub,abs_neg] at he
    have h1 := cap_bound i hh ha (T := T) (by linarith)
    have h2 : |y+sgn i*h| ≤ r+h :=
      (abs_add_le _ _).trans (add_le_add ha (by simp [abs_mul,abs_of_nonneg hh]))
    have h3 := ih h2 (by linarith) hz
    linarith only [h1,h3]

theorem upper (H : Line 0 0 t g) : g ≤ t^5 := by
  have ht : 0 ≤ t := (abs_nonneg _).trans H.bound
  have h := H.lower_cap (by simp : |(0:ℝ)| ≤ 0) (zero_add _)
  rcases ht.eq_or_lt with h0|hp
  · subst t; simpa using h
  simpa [cap,show ¬ t ≤ t/2 by linarith,show 0 ≤ t/2 by linarith] using h

theorem split (H : Line a b t g) (hab : a*b ≤ 0) :
    ∃ r s p q : ℝ, r+s=t ∧ p+q=g ∧ Line a 0 r p ∧ Line 0 b s q := by
  induction H with
  | nil y =>
    have : y = 0 := by nlinarith [sq_nonneg y]
    subst y
    exact ⟨0,0,0,0,by ring,by ring,nil _,nil _⟩
  | @cons y z t h v i hh H ih =>
    by_cases ho : (y+sgn i*h)*z ≤ 0
    · obtain ⟨r,s,p,q,hrt,hpg,h1,h2⟩ := ih ho
      exact ⟨h+r,s,yGain i y h+p,q,by linarith,by linarith,cons i hh h1,h2⟩
    have hy : y*(y+sgn i*h) ≤ 0 := by
      have h0 := lt_of_not_ge ho
      rcases mul_pos_iff.mp h0 with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left hab h2) h1.le
      · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) h1.le
    let l := -(sgn i*y)
    have h1 : 0 ≤ l := by
      unfold l
      cases i <;> norm_num [sgn] at hy ⊢ <;> nlinarith
    have h2 : l ≤ h := by
      unfold l
      cases i <;> norm_num [sgn] at hy ⊢ <;> nlinarith
    have h3 : y+sgn i*l = 0 := by simp [l,sgn_mul]
    have h4 : 0+sgn i*(h-l) = y+sgn i*h := by linarith
    have hp := step i y h1
    rw [h3] at hp
    have hq := step i 0 (sub_nonneg.mpr h2)
    rw [h4] at hq
    refine ⟨_,_,_,_,by ring,?_,hp,hq.append H⟩
    unfold yGain
    rw [h3,h4]
    ring
end Line

theorem gain_le (hw : Positive w) (hy : Y w 0 = 0) : gain w 0 ≤ duration w ^ 5 := by
  have hh := Line.of_word hw 0
  rw [hy] at hh
  exact hh.upper

theorem two_caps {a b t h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : h ≤ a) (hb' : h ≤ b) (ht : a+b=t) :
    a^5+b^5 ≤ t^2*(t-h)^3 := by
  have h1 := pow_le_pow_left₀ ha (show a ≤ t-h by linarith) 3
  have h2 := pow_le_pow_left₀ hb (show b ≤ t-h by linarith) 3
  have h3 := mul_le_mul_of_nonneg_right (show a^2+b^2 ≤ t^2 by
    rw [← ht]; nlinarith) (pow_nonneg (by linarith : 0 ≤ t-h) 3)
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg a),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg b),h3]

theorem gain_same (hw : Positive (d :: (w ++ [e]))) (he : d.1.2 = e.1.2)
    (hy : Y (d :: (w ++ [e])) 0 = 0) :
    gain (d :: (w ++ [e])) 0 ≤ duration (d :: (w ++ [e])) ^ 2 *
      (duration (d :: (w ++ [e])) - min d.2 e.2)^3 := by
  obtain ⟨hd,hw⟩ := positive_cons.mp hw
  obtain ⟨hw,hew⟩ := positive_append.mp hw
  have he' := (positive_cons.mp hew).1
  let a := 0+sy d*d.2
  let b := Y w a
  have hb : b+sy e*e.2 = 0 := by simpa only [Y,Y_append] using hy
  have hs : a*b ≤ 0 := by
    have h : b = -(sy e*e.2) := by linarith
    rw [h]
    unfold a sy
    rw [he]
    cases e.1.2 <;> norm_num [sgn] <;> nlinarith
  obtain ⟨r,s,p,q,ht,hg,h1,h2⟩ := (Line.of_word hw a).split hs
  have hr : 0 ≤ r := (abs_nonneg _).trans h1.bound
  have hq : 0 ≤ s := (abs_nonneg _).trans h2.bound
  have h3 := Line.step e.1.2 b he'.le
  rw [show b+sgn e.1.2*e.2 = 0 from hb] at h3
  have hu := ((Line.step d.1.2 0 hd.le).append h1).upper
  have hv := (h2.append h3).upper
  have hh := two_caps (add_nonneg hd.le hr) (add_nonneg hq he'.le)
    (show min d.2 e.2 ≤ d.2+r by linarith [min_le_left d.2 e.2])
    (show min d.2 e.2 ≤ s+e.2 by linarith [min_le_right d.2 e.2])
    (show (d.2+r)+(s+e.2)=duration (d :: (w++[e])) by
      simp only [duration,duration_append]; linarith)
  apply le_trans _ hh
  simp only [gain,gain_append]
  change yGain d.1.2 0 d.2 + (gain w a + (yGain e.1.2 b e.2+0)) ≤ _
  linarith only [hu,hv,hg]

/-! Open endpoints, used only for the short correcting words. -/
theorem gain_open (hw : Positive w) (hy : |y| ≤ t) :
    gain w y ≤ 16*(t+duration w)^5-16*t^5 := by
  induction w generalizing y t with
  | nil => simp [duration,gain]
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    have hy' : |y+sy d*d.2| ≤ t+d.2 :=
      (abs_add_le _ _).trans (add_le_add hy (by simp [sy,abs_mul,abs_of_pos hd]))
    have h := ih hw hy'
    rw [gain,duration,← add_assoc]
    linarith only [h,gain_left d.1.2 hd.le hy]

theorem gain_nonneg (hw : Positive w) (y : ℝ) : 0 ≤ gain w y := by
  induction w generalizing y with
  | nil => exact le_rfl
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    apply add_nonneg _ (ih hw (y+sy d*d.2))
    have h : Odd 5 := by decide
    unfold yGain
    cases d.1.2 <;> norm_num [sgn] <;>
      linarith only [h.pow_le_pow.mpr (show y + -d.2 ≤ y by linarith),
        h.pow_le_pow.mpr (show y ≤ y+d.2 by linarith)]

theorem cost_open (hw : Positive w) (hx : |x| ≤ t) :
    cost w x ≤ 4*(t+duration w)^3-4*t^3 := by
  induction w generalizing x t with
  | nil => simp [duration,cost]
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    have hx' : |x+sx d*d.2| ≤ t+d.2 :=
      (abs_add_le _ _).trans (add_le_add hx (by simp [sx,abs_mul,abs_of_pos hd]))
    have h := ih hw hx'
    have h1 : |2*x+sgn d.1.1*d.2| ≤ 2*t+d.2 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_sgn,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [hx]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    rw [cost,duration,← add_assoc,x_cost_eq]
    linarith only [h,mul_le_mul_of_nonneg_left h2 hd.le]

theorem gross_bounds (hw : Positive w) :
    0 ≤ gain w 0 ∧ gain w 0 ≤ 16*duration w^5 ∧ cost w 0 ≤ 4*duration w^3 :=
  ⟨gain_nonneg hw _,by simpa using gain_open hw (y := 0) (t := 0) (by simp),
    by simpa using cost_open hw (x := 0) (t := 0) (by simp)⟩

end Switching.Four
