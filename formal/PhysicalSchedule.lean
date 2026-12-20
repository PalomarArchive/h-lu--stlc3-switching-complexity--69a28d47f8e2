import PhysicalModes

/-! Exact physical schedules. All labels and all positive durations are
kept when passing to the two-mode alphabet used in the estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F G : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}


namespace Two.Trip

def schedule : {a b : State} → Trip F C a b → List (ℝ × ℝ)
  | _,_,.nil _ => []
  | _,_,.cons (u := u) _ v w => (u,v.h)::w.schedule

@[simp] theorem schedule_map (v : Trip F C a b) :
    v.schedule.map Prod.fst = v.labels := by
  induction v with
  | nil => rfl
  | cons _ _ _ ih => simp [schedule,labels,ih]

@[simp] theorem schedule_length (v : Trip F C a b) : v.schedule.length = v.len := by
  simpa only [List.length_map,labels_length] using congrArg List.length (schedule_map v)

@[simp] theorem schedule_time (v : Trip F C a b) : Physical.duration v.schedule = v.time := by
  induction v with
  | nil => rfl
  | cons _ _ _ ih => simp [schedule,time,Physical.duration,ih]

theorem schedule_positive (v : Trip F C a b) :
    ∀ p ∈ v.schedule, C p.1 ∧ 0 < p.2 := by
  induction v with
  | nil => simp [schedule]
  | cons hu s w ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨hu,s.pos⟩
    exact ih _ hp

end Two.Trip

namespace Physical
namespace Coding
variable (B : Coding V F C)

def convertWord (w : List (ι × ℝ)) : List (ℝ × ℝ) :=
  w.map fun p => (B.code p.1,p.2)

@[simp] theorem convertWord_length (w : List (ι × ℝ)) :
    (B.convertWord w).length = w.length := by simp [convertWord]

@[simp] theorem convertWord_time (w : List (ι × ℝ)) :
    duration (B.convertWord w) = duration w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨j,h⟩ := p
    simp [convertWord,duration] at ih ⊢
    exact ih

theorem convertWord_changes [DecidableEq ι] (hi : Function.Injective B.code)
    (w : List (ι × ℝ)) : changes (B.convertWord w) = changes w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨j,h⟩ := p
    cases w with
    | nil => rfl
    | cons p w =>
      obtain ⟨k,t⟩ := p
      change changes ((B.code j,h)::(B.code k,t)::B.convertWord w) = _
      conv_lhs => rw [changes]
      conv_rhs => rw [changes]
      simp only [hi.eq_iff]
      exact congrArg (_+·) ih

variable (hv : ∀ j, Continuous (V j))
include hv

theorem read (v : Trip F C a b) (he : v.schedule = B.convertWord w) :
    Path V w a b := by
  induction v generalizing w with
  | nil a =>
    cases w with
    | nil => rfl
    | cons => contradiction
  | @cons a c b u hu p v ih =>
    cases w with
    | nil => contradiction
    | cons l w =>
      obtain ⟨j,t⟩ := l
      change (u,p.h)::v.schedule = (B.code j,t)::B.convertWord w at he
      obtain ⟨he,hv'⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨c,(B.leg hv _).mpr ⟨p,rfl⟩,ih hv'⟩

theorem path_iff : Path V w a b ↔ ∃ v : Trip F C a b, v.schedule = B.convertWord w := by
  refine ⟨?_,fun ⟨v,h⟩ => B.read hv v h⟩
  intro hp
  induction w generalizing a with
  | nil =>
    change a = b at hp
    exact hp ▸ (show ∃ v : Trip F C a a, v.schedule = B.convertWord [] from ⟨.nil a,rfl⟩)
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨c,hs,hw⟩ := hp
    obtain ⟨s,rfl⟩ := (B.leg hv _).mp hs
    obtain ⟨v,he⟩ := ih hw
    exact ⟨.cons (B.allowed j) s v,congrArg ((B.code j,s.h)::·) he⟩

theorem write (v : Trip F C a b) : ∃ w, Path V w a b ∧ v.schedule = B.convertWord w := by
  suffices ∃ w, v.schedule = B.convertWord w from
    this.imp fun _ he => ⟨B.read hv v he,he⟩
  induction v with
  | nil => exact ⟨[],rfl⟩
  | @cons a c b u hu p v ih =>
    obtain ⟨j,rfl⟩ := B.onto _ hu
    obtain ⟨w,hw⟩ := ih
    exact ⟨(j,p.h)::w,congrArg ((B.code j,p.h)::·) hw⟩
end Coding

theorem discrete_injective (F : Pair) : Function.Injective (discrete F).code := by
  intro i j h
  cases i <;> cases j <;> norm_num [discrete,sgn] at *

theorem interval_injective (F : Pair) : Function.Injective (interval F).code := by
  intro i j h
  apply Subtype.ext
  change 2*i.val-1 = 2*j.val-1 at h
  linarith

theorem discrete_changes (F : Pair) (w : List (Bool × ℝ)) :
    changes ((discrete F).convertWord w) = changes w :=
  (discrete F).convertWord_changes (discrete_injective F) w

theorem interval_changes (F : Pair) (w : List (Weight × ℝ)) :
    changes ((interval F).convertWord w) = changes w :=
  (interval F).convertWord_changes (interval_injective F) w

theorem discrete_weight (F : Pair) (j : Bool) :
    wt ((discrete F).code j) = if j then 1 else 0 := by
  cases j <;> norm_num [wt,discrete,sgn]

theorem interval_weight (F : Pair) (p : Weight) : wt ((interval F).code p) = p.val := by
  simp only [wt,interval]
  ring
end Physical

end Switching
