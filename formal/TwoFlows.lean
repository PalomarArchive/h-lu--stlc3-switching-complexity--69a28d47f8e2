module
public import MCSSStatementBase

public import SwitchFlows
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Two vector fields, two alphabets, and exact concatenations of classical solutions.
A trip has a concrete curve on every leg. The empty trip is an internal identity only. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Switching.Two
open Set Metric Filter
open scoped Topology





















theorem end_pc {u : ℝ} (h : End u) : PC u := by
  rcases h with rfl|rfl <;> norm_num [PC]




















variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}




theorem Leg.On.left {s : Leg F u a b} {P : State → Prop} (h : s.On P) : P a :=
  s.start ▸ h 0 ⟨le_rfl,s.pos.le⟩

theorem Leg.On.right {s : Leg F u a b} {P : State → Prop} (h : s.On P) : P b :=
  s.finish ▸ h s.h ⟨s.pos.le,le_rfl⟩

namespace Trip












theorem labels_length (w : Trip F C a b) : w.labels.length = w.len := by
  induction w with
  | nil => rfl
  | cons _ _ _ ih => simp [labels,len,ih]





theorem On.left {w : Trip F C a b} {P : State → Prop} (h : w.On P) : P a := by
  cases w with
  | nil => exact h
  | cons => rw [On] at h; exact h.1.left

theorem On.right {w : Trip F C a b} {P : State → Prop} (h : w.On P) : P b := by
  induction w with
  | nil => exact h
  | cons _ _ _ ih => rw [On] at h; exact ih h.2

theorem On.imp {w : Trip F C a b} {P Q : State → Prop} (h : w.On P)
    (f : ∀ a, P a → Q a) : w.On Q := by
  induction w with
  | nil a => exact f a h
  | cons _ s _ ih =>
    rw [On] at h ⊢
    exact ⟨fun t ht => f _ (h.1 t ht),ih h.2⟩

theorem On.and {w : Trip F C a b} {P Q : State → Prop} (h : w.On P) (g : w.On Q) :
    w.On (fun a => P a ∧ Q a) := by
  induction w with
  | nil => exact ⟨h,g⟩
  | cons _ s _ ih =>
    rw [On] at h g ⊢
    exact ⟨fun t ht => ⟨h.1 t ht,g.1 t ht⟩,ih h.2 g.2⟩

theorem nonneg (w : Trip F C a b) : 0 ≤ w.time := by
  induction w with
  | nil => exact le_rfl
  | cons _ s _ ih => exact add_nonneg s.pos.le ih

theorem time_pos_iff (w : Trip F C a b) : 0 < w.time ↔ 0 < w.len := by
  cases w with
  | nil => simp [time,len]
  | cons _ s w => exact iff_of_true (add_pos_of_pos_of_nonneg s.pos w.nonneg) (Nat.succ_pos _)

def append : {a b : State} → Trip F C a b → Trip F C b c → Trip F C a c
  | _, _, .nil _, v => v
  | _, _, .cons h s t, v => .cons h s (t.append v)

@[simp] theorem append_time (w : Trip F C a b) (v : Trip F C b c) :
    (w.append v).time = w.time + v.time := by
  induction w with
  | nil => simp [append,time]
  | cons _ _ _ ih => simp [append,time,ih,add_assoc]

@[simp] theorem append_len (w : Trip F C a b) (v : Trip F C b c) :
    (w.append v).len = w.len + v.len := by
  induction w with
  | nil => simp [append,len]
  | cons _ _ _ ih => simp [append,len,ih]; omega

def castAlphabet (h : ∀ {u}, C u → D u) : {a b : State} → Trip F C a b → Trip F D a b
  | _, _, .nil _ => .nil _
  | _, _, .cons hu s t => .cons (h hu) s (t.castAlphabet h)

@[simp] theorem cast_time (h : ∀ {u}, C u → D u) (w : Trip F C a b) :
    (w.castAlphabet h).time = w.time := by
  induction w <;> simp [castAlphabet,time, *]

@[simp] theorem cast_len (h : ∀ {u}, C u → D u) (w : Trip F C a b) :
    (w.castAlphabet h).len = w.len := by
  induction w <;> simp [castAlphabet,len, *]

end Trip













theorem reach_mono (h : ∀ {u}, C u → D u) {T : ℝ} {N : ℕ} :
    reach F C T N ⊆ reach F D T N := by
  rintro q ⟨w,hw⟩
  exact ⟨w.castAlphabet h, by simpa using hw⟩

theorem Blocked.no_uniform (h : Blocked F C) : ¬ UniformBound F C := by
  rintro ⟨N,hN⟩
  obtain ⟨δ,hδ,hz⟩ := h N
  have hf : Continuous (fun z : ℝ => ((0,0,z) : State)) := by fun_prop
  have h0 : reach F C δ N ∈ 𝓝 ((0,0,0) : State) :=
    mem_interior_iff_mem_nhds.mp (hN δ hδ)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt (x := 0) h0)
  apply hz (-r/2) (by linarith)
  apply hb
  simp [Metric.mem_ball,abs_of_pos hr,hr]

end Switching.Two
