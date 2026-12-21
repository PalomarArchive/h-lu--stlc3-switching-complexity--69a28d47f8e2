module
public import MCSSStatementBase

public import SwitchFlows

@[expose] public section

/-! A lower bound for every word returning to the vertical axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching
open Set

private noncomputable def cap (T t : ℝ) : ℝ :=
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

private lemma y_bound {w : Word} (hw : Positive w) (p : State) :
    |(run w p).2.1 - p.2.1| ≤ duration w := by
  induction w generalizing p with
  | nil => simp [run, duration]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := positive_cons.mp hw
    rw [run, duration, add_comm a.2]
    refine (abs_sub_le _ (flow a.1 p a.2).2.1 _).trans
      (add_le_add (ih hw _) ?_)
    simp [flow, abs_mul, abs_of_pos ha]

private lemma x_general (b : Bool) (x : ℝ) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    3*u^2*h - 2*u^3 ≤ xCost b x h := by
  have eq : xCost b x h = h^3 + 3*h*(2*x + sgn b*h)^2 := by
    cases b <;> simp [xCost, sgn] <;> ring
  rw [eq]
  linarith only [mul_nonneg (sq_nonneg (h-u))
    (show 0 ≤ h+2*u by linarith), mul_nonneg hh (sq_nonneg (2*x+sgn b*h))]

private lemma x_end (b : Bool) (x : ℝ) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    (he : x = 0 ∨ x + sgn b * h = 0) :
    3*u^2*h - u^3 ≤ xCost b x h := by
  have eq : xCost b x h = 4*h^3 := by
    rcases he with he | he
    · rw [he]
      cases b <;> simp [xCost, sgn]
      ring
    · have hx : x = -(sgn b * h) := by linarith
      rw [hx]
      cases b <;> simp [xCost, sgn]
      ring
  rw [eq]
  linarith only [mul_nonneg (sq_nonneg (2*h-u)) (add_nonneg hh hu)]

/-- A nonempty suffix gets a credit on its last piece, which ends at x=0. -/
private lemma suffix {w : Word} {T a u : ℝ} (hu : 0 ≤ u)
    (hw : Positive w) (hne : w ≠ []) (p : State) (hs : |p.2.1| ≤ a)
    (ht : a + duration w = T) (hx : (run w p).1 = 0) (hy : (run w p).2.1 = 0) :
    p.2.2 + cap T a + 3*u^2*duration w - 2*w.length*u^3 + u^3 ≤
      (run w p).2.2 + cap T T := by
  induction w generalizing p a with
  | nil => exact False.elim (hne rfl)
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    let r := flow d.1 p d.2
    have hr : |r.2.1| ≤ duration w := by
      have hb := y_bound hw r
      change (run w r).2.1 = 0 at hy
      simpa [hy] using hb
    rw [duration] at ht
    have ht' : a + d.2 + duration w = T := by linarith
    have hg := cap_bound d.1.2 hd.le hs (T := T) (by
      change |r.2.1| ≤ _
      linarith)
    have he : r.2.2 = p.2.2 + xCost d.1.1 p.1 d.2 - yGain d.1.2 p.2.1 d.2 := rfl
    rw [duration, List.length_cons, Nat.cast_add, Nat.cast_one, run]
    change _ ≤ (run w r).2.2 + cap T T
    by_cases h : w = []
    · subst w
      simp only [duration, run, List.length_nil, Nat.cast_zero] at ht' hx ⊢
      have hcap : cap T (a+d.2) = cap T T := by rw [show a+d.2 = T by linarith]
      have hc := x_end d.1.1 p.1 hd.le hu (Or.inr hx)
      linarith only [hcap,hg,he,hc]
    · have hr' : |r.2.1| ≤ a+d.2 := by
        change |p.2.1 + sgn d.1.2 * d.2| ≤ _
        refine (abs_add_le _ _).trans (add_le_add hs ?_)
        simp [abs_mul, abs_of_pos hd]
      have H := ih hw h r hr' ht' hx hy
      have hc := x_general d.1.1 p.1 hd.le hu
      linarith only [H,hg,he,hc]


/-- A supporting-line estimate valid at any reference length u ≥ 0. -/
theorem word_bound {w : Word} {z u : ℝ} {N : ℕ}
    (hu : 0 ≤ u) (hw : Positive w) (hne : w ≠ []) (hn : w.length ≤ N+1)
    (hend : run w 0 = (0,0,z)) :
    3*u^2*duration w - 2*(N:ℝ)*u^3 ≤ z + (duration w)^5 := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons d w =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    let r := flow d.1 0 d.2
    let T := d.2 + duration w
    have hp : 0 < T := add_pos_of_pos_of_nonneg hd (duration_nonneg hw)
    change run w r = (0,0,z) at hend
    have hne' : w ≠ [] := by
      intro hem
      rw [hem, run] at hend
      have hx := congrArg Prod.fst hend
      have he : |r.1| = d.2 := by simp [r,flow,abs_mul,abs_of_pos hd]
      rw [hx] at he
      simp at he
      linarith
    have hs : |r.2.1| ≤ d.2 := by simp [r,flow,abs_mul,abs_of_pos hd]
    have hq : |r.2.1| ≤ T - (0+d.2) := by
      have hb := y_bound hw r
      rw [hend] at hb
      simpa [T] using hb
    have hg := cap_bound d.1.2 hd.le (y := 0) (a := 0) (T := T)
      (by simp) hq
    have hc := x_end d.1.1 0 hd.le hu (Or.inl rfl)
    have H := suffix hu hw hne' r hs (T := T) rfl (by rw [hend]) (by rw [hend])
    have hz : r.2.2 = 0 + xCost d.1.1 0 d.2 - yGain d.1.2 0 d.2 := rfl
    have ht : cap T T = T^5 := by simp [cap, show ¬ T ≤ T/2 by linarith]
    have hz0 : cap T 0 = 0 := by simp [cap, show 0 ≤ T/2 by linarith]
    rw [hend,ht] at H
    rw [zero_add,hz0] at hg
    have hlen : (w.length : ℝ) ≤ N := by
      have : w.length ≤ N := Nat.le_of_succ_le_succ hn
      exact_mod_cast this
    have hn' := mul_le_mul_of_nonneg_right hlen (pow_nonneg hu 3)
    change 3*u^2*(d.2 + duration w) - 2*(N:ℝ)*u^3 ≤ z + T^5
    linarith only [H,hg,hc,hz,hn']

theorem negative_requires_many {N : ℕ} {T z : ℝ} (hz : z < 0)
    (hr : (0,0,z) ∈ reach T N) : 1 < (N:ℝ)*T := by
  obtain ⟨w,hne,hw,hn,ht,hc⟩ := hr
  have H := word_bound (sq_nonneg (duration w)) hw hne hn ((chain_iff hw _ _).mp hc)
  by_contra! h
  have ha := (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) N)).trans h
  have hb := mul_nonneg (pow_nonneg (duration_nonneg hw) 5) (sub_nonneg.mpr ha)
  linarith only [H,hz,hb]

theorem interior_requires_many {N : ℕ} {T : ℝ}
    (hi : (0 : State) ∈ interior (reach T N)) : 1 < (N:ℝ)*T := by
  have hf : Continuous (fun z : ℝ => ((0,0,z) : State)) := by fun_prop
  have hh : reach T N ∈ nhds ((0,0,0) : State) := mem_interior_iff_mem_nhds.mp hi
  have pre := hf.continuousAt (x := 0) hh
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp pre
  apply negative_requires_many (show -(δ/2) < 0 by linarith)
  apply hb
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ] using
    (show δ/2 < δ by linarith)

theorem no_uniform_bound : ¬ UniformBound := by
  rintro ⟨N,h⟩
  have hn : 0 < (N:ℝ)+1 := by positivity
  have ht := interior_requires_many (h (1/((N:ℝ)+1)) (by positivity))
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ hn] at ht
  linarith
end Switching
