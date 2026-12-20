import ActiveClock
import CompareCost

/-! Parameterizing a word by its active clock. At a jump read the state
after the jump. The trace still contains all states traversed at that time. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ}
variable {C : Alphabet} {a₀ b₀ c₀ q q' : State} {u s t : ℝ}
variable {a b c a' b' c' : State} {f : State → ℝ} {v : Leg F u a b}
  {w : Trip F C a b} {w' : Trip G C a' b'}
open MeasureTheory

namespace Trip


/-- Right-hand convention, also after an initial or terminal string of jumps. -/
def read : {a b : State} → Trip F C a b → ℝ → State
  | a, _, .nil _, _ => a
  | _, _, .cons (u := u) _ v w, s =>
    if s < wt u*v.h then v.g (s/wt u) else w.read (s-wt u*v.h)

theorem read_trace (w : Trip F C a b) (hs : s ∈ Icc 0 w.clock) :
    w.Trace s (w.read s) := by
  induction w generalizing s with
  | nil =>
    have he : s = 0 := le_antisymm hs.2 hs.1
    exact ⟨he,rfl⟩
  | @cons a b c u hu v w ih =>
    rw [clock_cons] at hs
    rw [Trace,read]
    split
    next h =>
      have hp : 0 < wt u := pos_of_mul_pos_left (hs.1.trans_lt h) v.pos.le
      exact Or.inl ⟨_,⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩,
        (mul_div_cancel₀ s hp.ne').symm,rfl⟩
    next h => exact Or.inr (ih ⟨sub_nonneg.mpr (le_of_not_gt h),by linarith [hs.2]⟩)

theorem read_terminal (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) : w.read w.clock = b := by
  induction w with
  | nil => rfl
  | @cons a b c u hu v w ih =>
    rw [read,clock_cons,ite_eq_right (not_lt.mpr (le_add_of_nonneg_right (w.clock_nonneg hc))),
      add_sub_cancel_left,ih]

theorem Paired.read {P : State → State → Prop} (h : Paired P w w')
    (hs : s ∈ Icc 0 w.clock) : P (w.read s) (w'.read s) := by
  induction h generalizing s with
  | nil h => exact h
  | @cons a b c a' b' c' u hu v v' w w' ht hp _ ih =>
    rw [clock_cons] at hs
    rw [Trip.read,Trip.read,← ht]
    split
    next h =>
      have hh : 0 < wt u := pos_of_mul_pos_left (hs.1.trans_lt h) v.pos.le
      exact hp _ ⟨div_nonneg hs.1 hh.le,(div_le_iff₀ hh).mpr (by linarith)⟩
    next h => exact ih ⟨sub_nonneg.mpr (le_of_not_gt h),by linarith [hs.2]⟩

theorem Paired.trace {P : State → State → Prop} (h : Paired P w w')
    (hs : w'.Trace s q') : ∃ q, w.Trace s q ∧ P q q' := by
  induction h generalizing s with
  | nil h =>
    obtain ⟨rfl,rfl⟩ := hs
    exact ⟨_,⟨rfl,rfl⟩,h⟩
  | @cons a b c a' b' c' u hu v v' w w' ht hp _ ih =>
    rw [Trace,← ht] at hs
    rcases hs with ⟨t,ht',rfl,rfl⟩ | h'
    · exact ⟨_,trace_leg hu v w ht',hp _ ht'⟩
    obtain ⟨q,hq,hq'⟩ := ih h'
    exact ⟨q,Or.inr hq,hq'⟩

theorem integral_of_eq {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b))
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = ∫ t in a..b, f t := by
  refine ⟨?_,(intervalIntegral.integral_congr_Ioo_of_le hab h).symm⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf ⊢
  exact hf.congr_fun h measurableSet_Ioo

theorem read_head (hu : C u) (v : Leg F u a b) (w : Trip F C b c) (hp : 0 ≤ wt u)
    (hf : Continuous f) :
    IntervalIntegrable (fun t => f ((cons hu v w).read t)) volume 0 (wt u*v.h) ∧
    (∫ t in (0:ℝ)..wt u*v.h, f ((cons hu v w).read t)) = wt u*v.integral f := by
  rcases hp.eq_or_lt with hh|hh
  · rw [← hh,zero_mul,intervalIntegral.integral_same,zero_mul]
    exact ⟨.refl,rfl⟩
  have hi : IntervalIntegrable (fun s => f (v.g (s/wt u))) volume 0 (wt u*v.h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (mul_nonneg hh.le v.pos.le)
    apply (hf.comp_continuousOn v.cont).comp (f := fun s => s/wt u) (by fun_prop)
    intro s hs
    exact ⟨div_nonneg hs.1 hh.le,(div_le_iff₀ hh).mpr (by linarith only [hs.2])⟩
  have h := integral_of_eq (g := fun t => f ((cons hu v w).read t))
    (mul_nonneg hh.le v.pos.le) (fun s hs => by simp only [read,ite_eq_left hs.2]) hi
  refine ⟨h.1,h.2.trans ?_⟩
  rw [intervalIntegral.integral_comp_div (fun t => f (v.g t)) hh.ne',zero_div,
    mul_div_cancel_left₀ _ hh.ne']
  rfl

theorem read_integral (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) (hf : Continuous f) :
    IntervalIntegrable (fun s => f (w.read s)) volume 0 w.clock ∧
    (∫ s in (0:ℝ)..w.clock, f (w.read s)) = w.active f := by
  induction w with
  | nil =>
    exact ⟨.refl,intervalIntegral.integral_same⟩
  | @cons a b c u hu v w ih =>
    obtain ⟨hh,h₁⟩ := read_head hu v w (wt_mem (hc hu)).1 hf
    have hi := ih.1.comp_sub_right (wt u*v.h)
    rw [zero_add,add_comm w.clock] at hi
    obtain ⟨ht,h₂⟩ := integral_of_eq (g := fun t => f ((cons hu v w).read t))
      (le_add_of_nonneg_right (w.clock_nonneg hc))
      (fun t ht => by simp only [read,ite_eq_right (not_lt.mpr ht.1.le)]) hi
    rw [intervalIntegral.integral_comp_sub_right (fun t => f (w.read t)),sub_self,
      add_sub_cancel_left,ih.2] at h₂
    rw [clock_cons,← intervalIntegral.integral_add_adjacent_intervals hh ht,h₁,h₂,active_cons]
    exact ⟨hh.trans ht,rfl⟩

theorem unit_integral (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) (hf : Continuous f)
    (hL : 0 < L) (hw : w.clock = L) :
    IntervalIntegrable (fun t => f (w.read (L*t))) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f (w.read (L*t))) = w.active f/L := by
  obtain ⟨hi,he⟩ := w.read_integral hc hf
  rw [hw] at hi he
  have h := hi.comp_mul_left (c := L)
  rw [zero_div,div_self hL.ne'] at h
  refine ⟨h,?_⟩
  rw [intervalIntegral.integral_comp_mul_left (fun s => f (w.read s)) hL.ne',
    mul_zero,mul_one,he,smul_eq_mul,div_eq_inv_mul]

theorem read_ae (w : Trip F C a b) (hL : 0 < L) (r : ℝ) :
    ∀ᵐ t : ℝ, r+L*t ∈ Ioo 0 w.clock → ∃ u, C u ∧ 0 < wt u ∧
      HasDerivAt (fun x => w.read (r+L*x))
        ((L/wt u) • act F u (w.read (r+L*t))) t := by
  induction w generalizing r with
  | nil =>
    exact Eventually.of_forall fun _ ht => False.elim (lt_irrefl _ (ht.1.trans ht.2))
  | @cons a b c u hu v w ih =>
    have he : ∀ᵐ t : ℝ, t ≠ (wt u*v.h-r)/L := by rw [ae_iff]; simp
    filter_upwards [he,ih (r-wt u*v.h)] with t ht h hs
    have hn : r+L*t ≠ wt u*v.h := fun heq => ht ((eq_div_iff hL.ne').mpr (by linarith))
    have hd : HasDerivAt (fun x => r+L*x) L t := by
      simpa using ((hasDerivAt_id' t).const_mul L).const_add r
    rcases lt_or_gt_of_ne hn with hh|hh
    · have hp : 0 < wt u := pos_of_mul_pos_left (hs.1.trans hh) v.pos.le
      have ht' : (r+L*t)/wt u ∈ Ioo 0 v.h :=
        ⟨div_pos hs.1 hp,(div_lt_iff₀ hp).mpr (by linarith only [hh])⟩
      refine ⟨u,hu,hp,?_⟩
      rw [show (cons hu v w).read (r+L*t) = v.g ((r+L*t)/wt u) by rw [read,ite_eq_left hh]]
      apply ((v.ode _ ht').scomp t (hd.div_const (wt u))).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hh)] with x hx
      exact (show (cons hu v w).read (r+L*x) = v.g ((r+L*x)/wt u) by
        rw [read,ite_eq_left (show r+L*x < wt u*v.h from hx)])
    rw [clock_cons] at hs
    obtain ⟨p,hp,hp',hd'⟩ := h ⟨by linarith,by linarith only [hs.2]⟩
    have eq (x : ℝ) (hx : wt u*v.h < r+L*x) :
        (cons hu v w).read (r+L*x) = w.read (r-wt u*v.h+L*x) := by
      rw [read,ite_eq_right (not_lt.mpr hx.le),show r+L*x-wt u*v.h=r-wt u*v.h+L*x by ring]
    refine ⟨p,hp,hp',?_⟩
    rw [eq _ hh]
    exact hd'.congr_of_eventuallyEq ((hd.continuousAt.eventually (lt_mem_nhds hh)).mono eq)

end Trip

end Switching.Two
