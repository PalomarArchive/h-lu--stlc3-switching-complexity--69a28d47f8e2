module
public import MCSSStatementBase

public import ReducedSchedule

@[expose] public section

/-! An exact reduction of trajectories with the same active integrals and the correct positive piece count. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric MeasureTheory
open scoped Topology
variable {F G : Pair} {C : Alphabet} {i : Kind} {k : ℕ}
  {a b c a' b' : State} {u v t L : ℝ}
open Physical
variable {w : Trip F C a b} {w' : Trip G C a' b'}

theorem realise (w : Trip F C a b) (h : w.On (Regular F)) :
    ∃ z : Trip F C a b, z.schedule = pack w.schedule ∧
      z.time = w.time ∧ (∀ P, z.On P ↔ w.On P) ∧
      ∀ f : State → ℝ, Continuous f → z.active f = w.active f := by
  induction w with
  | nil a => exact ⟨.nil _,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩
  | @cons a b c u hu s w ih =>
    rw [Trip.On] at h
    obtain ⟨z,he,ht,hp,hz⟩ := ih h.2
    rw [Trip.schedule,pack,← he]
    cases z with
    | nil b =>
      exact ⟨.cons hu s (.nil b),rfl,by rw [Trip.time,ht,Trip.time],
        fun P => and_congr Iff.rfl (hp P),
        fun f hf => by rw [Trip.active_cons,hz f hf,Trip.active_cons]⟩
    | @cons b d c v hv r z =>
      by_cases h₀ : u = v
      · subst v
        obtain ⟨l,hl,hp',hi⟩ := s.integral_join r (h.1.right u)
        refine ⟨.cons hu l z,?_,?_,?_,?_⟩
        · simp [Trip.schedule,hl,prepend]
        · simp only [Trip.time] at ht ⊢
          linarith only [ht,hl]
        · intro P
          rw [Trip.On,hp' P,and_assoc,Trip.On,← hp P,Trip.On]
        intro f hf
        rw [Trip.active_cons,hi f hf,Trip.active_cons,← hz f hf,Trip.active_cons]
        ring
      exact ⟨.cons hu s (.cons hv r z),by simp only [Trip.schedule,prepend,ite_eq_right h₀],
        by rw [Trip.time,ht,Trip.time],
        fun P => and_congr Iff.rfl (hp P),
        fun f hf => by rw [Trip.active_cons,hz f hf,Trip.active_cons]⟩

theorem reduced (w : Trip F i.allows a b) (h : w.On (Regular F)) (ht : 0 < w.time) :
    ∃ z : Trip F i.allows a b, z.schedule = pack w.schedule ∧
      z.time = w.time ∧ z.len = changes w.schedule + 1 ∧
      changes z.schedule = changes w.schedule ∧ z.liveCount = q w.schedule ∧
      i.m*(z.liveCount:ℝ) ≤ (changes w.schedule:ℝ)+i.m ∧
      ∀ f : State → ℝ, Continuous f → z.active f = w.active f := by
  obtain ⟨z,he,hz,_,hf⟩ := realise w h
  have hl : w.schedule ≠ [] :=
    List.ne_nil_of_length_pos (by rw [w.schedule_length]; exact w.time_pos_iff.mp ht)
  have hq : z.liveCount = q w.schedule := by rw [← live_schedule,he,q]
  refine ⟨z,he,hz,?_,by rw [he,(count _).1],hq,?_,hf⟩
  · rw [← z.schedule_length,he,(count _).2 hl]
  rw [hq]
  exact switches i _ fun _ hp => (w.schedule_positive _ hp).1

theorem paired {J : Shape F k} {J' : Shape G k}
    (hc : ∀ {u}, C u → PC u) (hw : w.On (fun x => ‖x‖ ≤ J.r))
    (hw' : w'.On (fun x => ‖x‖ ≤ J'.r)) (he : w.schedule = w'.schedule)
    (ha : a.1 = a'.1) : Trip.Paired (fun x y => x.1 = y.1) w w' := by
  induction w generalizing a' with
  | nil a =>
    cases w' with
    | nil => exact .nil ha
    | cons => simp [Trip.schedule] at he
  | @cons a b c u hu s z ih =>
    cases w' with
    | nil => simp [Trip.schedule] at he
    | @cons a' b' c' v hv r z' =>
      simp only [Trip.schedule,List.cons.injEq,Prod.mk.injEq] at he
      obtain ⟨⟨rfl,ht⟩,he⟩ := he
      rw [Trip.On] at hw hw'
      have hp := hc hu
      refine .cons ht ?_ (ih hw.2 hw'.2 he ?_)
      · intro t h
        rw [J.ray hp hw.1 h,J'.ray hp hw'.1 (by rwa [← ht]),ha]
      rw [J.ray_end hp hw.1,J'.ray_end hp hw'.1,ha,ht]

end Switching.Two.Reduction
