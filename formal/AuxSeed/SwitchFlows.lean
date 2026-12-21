module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
The four polynomial fields and their global flows. A trajectory segment is
continuous up to its two ends and solves the ODE on the open interval.
Concatenations use strictly positive durations. No closure of any set is taken.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProofSeedSwitching
open Set

abbrev State := ℝ × ℝ × ℝ
abbrev Mode := Bool × Bool
abbrev Piece := Mode × ℝ
abbrev Word := List Piece

def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

def field (m : Mode) (p : State) : State :=
  (sgn m.1, sgn m.2, 12 * p.1^2 - 80 * p.2.1^4)

abbrev px : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
abbrev py : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
abbrev pz : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem analytic_field (m : Mode) (p : State) : AnalyticAt ℝ (field m) p := by
  have x := px.analyticAt p
  have y := py.analyticAt p
  have z := ((analyticAt_const (v := (12:ℝ))).mul (x.pow 2)).sub
    ((analyticAt_const (v := (80:ℝ))).mul (y.pow 4))
  exact (analyticAt_const (v := sgn m.1)).prod
    ((analyticAt_const (v := sgn m.2)).prod z)

def xCost (b : Bool) (x h : ℝ) : ℝ :=
  4 * sgn b * ((x + sgn b * h)^3 - x^3)

def yGain (b : Bool) (y h : ℝ) : ℝ :=
  16 * sgn b * ((y + sgn b * h)^5 - y^5)

def flow (m : Mode) (p : State) (t : ℝ) : State :=
  (p.1 + sgn m.1 * t, p.2.1 + sgn m.2 * t,
   p.2.2 + xCost m.1 p.1 t - yGain m.2 p.2.1 t)

@[simp] theorem flow_zero (m : Mode) (p : State) : flow m p 0 = p := by
  simp [flow, xCost, yGain]

private theorem dline (b : Bool) (x t : ℝ) :
    HasDerivAt (fun h => x + sgn b * h) (sgn b) t := by
  simpa using (((hasDerivAt_id' t).const_mul (sgn b)).const_add x)

private theorem dcost (b : Bool) (x t : ℝ) :
    HasDerivAt (xCost b x) (12 * (x + sgn b * t)^2) t := by
  convert ((((dline b x t).pow 3).sub_const (x^3)).const_mul (4 * sgn b)) using 1
  · rfl
  cases b <;> norm_num [sgn] <;> ring

private theorem dgain (b : Bool) (y t : ℝ) :
    HasDerivAt (yGain b y) (80 * (y + sgn b * t)^4) t := by
  convert ((((dline b y t).pow 5).sub_const (y^5)).const_mul (16 * sgn b)) using 1
  · rfl
  cases b <;> norm_num [sgn] <;> ring

theorem flow_derivative (m : Mode) (p : State) (t : ℝ) :
    HasDerivAt (flow m p) (field m (flow m p t)) t :=
  (dline m.1 p.1 t).prodMk ((dline m.2 p.2.1 t).prodMk
    (((dcost m.1 p.1 t).const_add p.2.2).sub (dgain m.2 p.2.1 t)))

/-- The segment relation is phrased in terms of the original differential equation. -/
def Arc (m : Mode) (h : ℝ) (p q : State) : Prop :=
  ∃ f : ℝ → State, f 0 = p ∧ f h = q ∧ ContinuousOn f (Icc 0 h) ∧
    ∀ t ∈ Ioo 0 h, HasDerivAt f (field m (f t)) t

private theorem const_slope (f : ℝ → ℝ) {h c : ℝ} (hh : 0 < h)
    (hc : ContinuousOn f (Icc 0 h))
    (hd : ∀ t ∈ Ioo 0 h, HasDerivAt f c t) :
    f h = f 0 + c * h := by
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => c) hh hc hd
  rw [sub_zero, eq_div_iff hh.ne'] at he
  linarith

theorem arc_iff {m : Mode} {h : ℝ} {p q : State} (hh : 0 < h) :
    Arc m h p q ↔ flow m p h = q := by
  constructor
  · rintro ⟨f, rfl, rfl, hc, hd⟩
    have dx : ∀ t ∈ Ioo 0 h, HasDerivAt (fun s => (f s).1) (sgn m.1) t :=
      fun t ht => px.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have dy : ∀ t ∈ Ioo 0 h, HasDerivAt (fun s => (f s).2.1) (sgn m.2) t :=
      fun t ht => py.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have dz : ∀ t ∈ Ioo 0 h, HasDerivAt (fun s => (f s).2.2)
        (12 * (f t).1^2 - 80 * (f t).2.1^4) t :=
      fun t ht => pz.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hx := const_slope _ hh hc.fst dx
    have hy := const_slope _ hh hc.snd.fst dy
    let I := fun t => (f t).2.2 - 4 * sgn m.1 * (f t).1^3 + 16 * sgn m.2 * (f t).2.1^5
    have hI : ContinuousOn I (Icc 0 h) :=
      (hc.snd.snd.sub (continuousOn_const.mul (hc.fst.pow 3))).add
        (continuousOn_const.mul (hc.snd.fst.pow 5))
    have dI : ∀ t ∈ Ioo 0 h, HasDerivAt I 0 t := by
      intro t ht
      convert ((dz t ht).sub (((dx t ht).pow 3).const_mul (4 * sgn m.1))).add
        (((dy t ht).pow 5).const_mul (16 * sgn m.2)) using 1
      rcases m with ⟨a,b⟩
      cases a <;> cases b <;> norm_num [sgn] <;> ring
    have hz := const_slope _ hh hI dI
    simp only [I, zero_mul, add_zero] at hz
    refine Prod.ext hx.symm (Prod.ext hy.symm ?_)
    change (f 0).2.2 + xCost m.1 (f 0).1 h - yGain m.2 (f 0).2.1 h = (f h).2.2
    unfold xCost yGain
    rw [← hx, ← hy]
    linarith
  · rintro rfl
    exact ⟨flow m p, flow_zero m p, rfl,
      (continuous_iff_continuousAt.mpr fun t =>
        (flow_derivative m p t).continuousAt).continuousOn,
      fun t _ => flow_derivative m p t⟩

def Positive (w : Word) : Prop := ∀ a ∈ w, 0 < a.2

def duration : Word → ℝ
  | [] => 0
  | a :: w => a.2 + duration w

def run : Word → State → State
  | [], p => p
  | a :: w, p => run w (flow a.1 p a.2)

def Chain : Word → State → State → Prop
  | [], p, q => p = q
  | a :: w, p, q => ∃ r, Arc a.1 a.2 p r ∧ Chain w r q

@[simp] theorem positive_cons {a : Piece} {w : Word} :
    Positive (a :: w) ↔ 0 < a.2 ∧ Positive w := by simp [Positive]

@[simp] theorem positive_append {w v : Word} :
    Positive (w ++ v) ↔ Positive w ∧ Positive v := by
  simp [Positive, or_imp, forall_and]

@[simp] theorem run_append (w v : Word) (p : State) :
    run (w ++ v) p = run v (run w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (flow a.1 p a.2)

@[simp] theorem duration_append (w v : Word) :
    duration (w ++ v) = duration w + duration v := by
  induction w <;> simp [duration, *, add_assoc]

theorem duration_nonneg {w : Word} (hw : Positive w) : 0 ≤ duration w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := positive_cons.mp hw
    exact add_nonneg ha.le (ih hw)

theorem chain_iff {w : Word} (hw : Positive w) (p q : State) :
    Chain w p q ↔ run w p = q := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := positive_cons.mp hw
    simp only [Chain, arc_iff ha, ih hw, run, exists_eq_left']

/-- Budget N means at most N+1 strictly positive pieces. The empty word is excluded. -/
def reach (T : ℝ) (N : ℕ) : Set State :=
  { q | ∃ w : Word, w ≠ [] ∧ Positive w ∧ w.length ≤ N+1 ∧ duration w < T ∧ Chain w 0 q }

def STLC : Prop := ∀ T : ℝ, 0 < T → (0 : State) ∈ interior (⋃ N : ℕ, reach T N)

def UniformBound : Prop :=
  ∃ N : ℕ, ∀ T : ℝ, 0 < T → (0 : State) ∈ interior (reach T N)

end ProofSeedSwitching
