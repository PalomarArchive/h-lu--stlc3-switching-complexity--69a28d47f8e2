import LowSolution
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Finite physical concatenations for field germs. Each witness includes an actual
trajectory for every piece. An empty list will be useful inside constructions.
It is excluded from both reachable sets used in Proposition C.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal

abbrev Plane := ℝ × ℝ
abbrev Fields (ι E : Type) := ι → E → E
variable {ι E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : Fields ι E} {a b c : E} {f : E → E} {i : ι} {t T S : ℝ} {k m : ℕ}

def Regular (V : Fields ι E) : Prop := ∀ i, AnalyticAt ℝ (V i) 0

structure Arc (f : E → E) (a b : E) where
  h : ℝ
  pos : 0 < h
  g : ℝ → E
  start : g 0 = a
  finish : g h = b
  ode : ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t

inductive Trip (V : Fields ι E) : E → E → Type where
  | nil (a : E) : Trip V a a
  | cons {a b c : E} (i : ι) (s : Arc (V i) a b) (w : Trip V b c) : Trip V a c

def Trip.len : {a b : E} → Trip V a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ w => w.len + 1

def Trip.time : {a b : E} → Trip V a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons _ s w => s.h + w.time

def Trip.On (P : E → Prop) : {a b : E} → Trip V a b → Prop
  | _, _, .nil a => P a
  | _, _, .cons _ s w => (∀ t ∈ Icc 0 s.h, P (s.g t)) ∧ w.On P

def reachable (V : Fields ι E) (T : ℝ) (k : ℕ) : Set E :=
  {b | ∃ w : Trip V 0 b, 0 < w.len ∧ w.len ≤ k ∧ w.time < T}

def all (V : Fields ι E) (T : ℝ) : Set E :=
  {b | ∃ w : Trip V 0 b, 0 < w.len ∧ w.time < T}

def STLC (V : Fields ι E) : Prop := ∀ T, 0 < T → (0 : E) ∈ interior (all V T)
def Covers (V : Fields ι E) (k : ℕ) : Prop :=
  ∀ T, 0 < T → (0 : E) ∈ interior (reachable V T k)

def Short (V : Fields ι E) (T : ℝ) (k : ℕ) (b : E) : Prop :=
  ∃ w : Trip V 0 b, w.len ≤ k ∧ w.time < T

theorem Trip.nonneg (w : Trip V a b) : 0 ≤ w.time := by
  induction w with
  | nil => exact le_rfl
  | cons _ s _ ih => exact add_nonneg s.pos.le ih

theorem Trip.empty (w : Trip V a b) (h : w.len = 0) : a = b := by
  cases w with
  | nil => rfl
  | cons => simp [len] at h

theorem Trip.positive (w : Trip V a b) (h : 0 < w.len) : 0 < w.time := by
  cases w with
  | nil => simp [len] at h
  | cons _ s u => exact add_pos_of_pos_of_nonneg s.pos u.nonneg

theorem Trip.append (w : Trip V a b) (v : Trip V b c) :
    ∃ u : Trip V a c, u.len = w.len + v.len ∧ u.time = w.time + v.time := by
  induction w with
  | nil => exact ⟨v, by simp [len], by simp [time]⟩
  | cons i s w ih =>
    obtain ⟨u,hl,ht⟩ := ih v
    exact ⟨.cons i s u, by simp [len,hl,add_right_comm], by simp [time,ht,add_assoc]⟩

def single (s : Arc (V i) a b) : Trip V a b := .cons i s (.nil _)
@[simp] lemma single_len (s : Arc (V i) a b) : (single s).len = 1 := rfl
@[simp] lemma single_time (s : Arc (V i) a b) : (single s).time = s.h := by
  simp [single, Trip.time]

lemma Short.zero (h : 0 < T) : Short V T k 0 := ⟨.nil _, Nat.zero_le _, h⟩

lemma Short.mono (h : Short V T k b) (ht : T ≤ S) (hk : k ≤ m) : Short V S m b := by
  obtain ⟨w,hl,hw⟩ := h
  exact ⟨w,hl.trans hk,hw.trans_le ht⟩

lemma Short.add (h : Short V T k b) (s : Arc (V i) b c) (hs : s.h < S) :
    c ∈ reachable V (T+S) (k+1) := by
  obtain ⟨w,hl,hw⟩ := h
  obtain ⟨u,hu,ht⟩ := w.append (single s)
  simp only [single_len,single_time] at hu ht
  exact ⟨u,by omega,by omega,ht.trans_lt (add_lt_add hw hs)⟩

lemma Short.add' (h : Short V T k b) (s : Arc (V i) b c) (hs : s.h < S) :
    Short V (T+S) (k+1) c := by
  obtain ⟨w,_,hl,ht⟩ := h.add s hs
  exact ⟨w,hl,ht⟩

theorem Covers.mono (h : Covers V k) (hk : k ≤ m) : Covers V m := by
  intro T hT
  refine interior_mono ?_ (h T hT)
  rintro x ⟨w,h₁,h₂,h₃⟩
  exact ⟨w,h₁,h₂.trans hk,h₃⟩

theorem Covers.return_to_zero (h : Covers V k) (hT : 0 < T) :
    ∃ w : Trip V 0 0, 0 < w.len ∧ w.len ≤ k ∧ 0 < w.time ∧ w.time < T := by
  obtain ⟨w,hl,hk,ht⟩ := interior_subset (h T hT)
  exact ⟨w,hl,hk,w.positive hl,ht⟩

def push (e : E ≃L[ℝ] H) (V : Fields ι E) : Fields ι H :=
  fun i x => e (V i (e.symm x))

lemma Regular.push (h : Regular V) (e : E ≃L[ℝ] H) : Regular (Low.push e V) := by
  intro i
  exact (e.toContinuousLinearMap.analyticAt _).comp
    ((h i).comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) (map_zero _))

lemma Trip.map {W : Fields ι H} (e : E →L[ℝ] H)
    (he : ∀ i x, e (V i x) = W i (e x)) (w : Trip V a b) :
    ∃ u : Trip W (e a) (e b), u.len = w.len ∧ u.time = w.time := by
  induction w with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons i s _ ih =>
    obtain ⟨u,hl,ht⟩ := ih
    have hd (t) (hh : t ∈ Icc 0 s.h) :
        HasDerivWithinAt (e ∘ s.g) (W i (e (s.g t))) (Icc 0 s.h) t := by
      rw [← he]
      exact e.hasFDerivAt.comp_hasDerivWithinAt t (s.ode _ hh)
    exact ⟨.cons i ⟨s.h,s.pos,e ∘ s.g,congrArg e s.start,congrArg e s.finish,hd⟩ u,
      congrArg (·+1) hl, congrArg (s.h+·) ht⟩

theorem STLC.push (h : STLC V) (e : E ≃L[ℝ] H) : STLC (Low.push e V) := by
  intro T hT
  rw [mem_interior_iff_mem_nhds]
  have hc : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
  filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp (h T hT))] with x hx
  obtain ⟨w,hl,ht⟩ := hx
  have hm := w.map (W := Low.push e V) e.toContinuousLinearMap
    (fun i q => by simp [Low.push])
  simp only [ContinuousLinearEquiv.coe_coe] at hm
  rw [map_zero e,e.apply_symm_apply] at hm
  obtain ⟨u,hu,hu'⟩ := hm
  exact ⟨u,hu.symm ▸ hl,hu'.trans_lt ht⟩

theorem Short.unpush {e : E ≃L[ℝ] H} {x : H} (h : Short (Low.push e V) T k x) :
    Short V T k (e.symm x) := by
  obtain ⟨w,hl,ht⟩ := h
  have hm := w.map (W := V) e.symm.toContinuousLinearMap
    (fun i q => by simp [Low.push])
  simp only [ContinuousLinearEquiv.coe_coe] at hm
  rw [map_zero e.symm] at hm
  obtain ⟨u,hu,hu'⟩ := hm
  exact ⟨u,hu.trans_le hl,hu'.trans_lt ht⟩

theorem Covers.unpush {e : E ≃L[ℝ] H} (h : Covers (Low.push e V) k) : Covers V k := by
  intro T hT
  rw [mem_interior_iff_mem_nhds]
  have hc : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp (h T hT))] with x hx
  obtain ⟨w,hn,hl,ht⟩ := hx
  have hm := w.map (W := V) e.symm.toContinuousLinearMap
    (fun i q => by simp [Low.push])
  simp only [ContinuousLinearEquiv.coe_coe] at hm
  rw [map_zero e.symm,e.symm_apply_apply] at hm
  obtain ⟨u,hu,hu'⟩ := hm
  exact ⟨u,hu.symm ▸ hn,hu.trans_le hl,hu'.trans_lt ht⟩

end Switching.Low
