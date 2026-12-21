module
public import MCSSStatementBase

public import PaperSampleTables

@[expose] public section

/-! Decode the three positive closing times on either physical alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Physical
open scoped Topology NNReal

variable {ι : Type} {Z : ι → State → State} {jP jM : ι}
  {F G M : Pair} {i : Kind} {k n : ℕ} {a b : State} {C : Alphabet}
  {T r x y c ν ν₁ β d : ℝ} {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}

theorem three_labels (w : Trip F End a b) (h : w.labels = [1,-1,1]) :
    ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧ w.schedule = [(1,t),(-1,u),(1,v)] := by
  have hp := w.schedule_positive
  rw [← Trip.schedule_map] at h
  generalize w.schedule = l at hp h ⊢
  rcases l with _|⟨⟨p,t⟩,l⟩
  · simp at h
  rcases l with _|⟨⟨q,u⟩,l⟩
  · simp at h
  rcases l with _|⟨⟨r,v⟩,l⟩
  · simp at h
  rcases l with _|⟨_,_⟩
  · simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨t,u,v,(hp ((1:ℝ),t) (by simp)).2,(hp ((-1:ℝ),u) (by simp)).2,
      (hp ((1:ℝ),v) (by simp)).2,rfl⟩
  simp at h

theorem cast_schedule (h : ∀ {u}, End u → C u) (w : Trip F End a b) :
    (w.castAlphabet h).schedule = w.schedule := by
  induction w <;> simp [Trip.castAlphabet,Trip.schedule, *]

theorem tail_path (D : Coding Z F C) (hz : ∀ j, Continuous (Z j))
    (hp : D.code jP = 1) (hm : D.code jM = -1)
    (hc : ∀ {u}, End u → C u)
    (w : Trip F End a b) (h : w.labels = [1,-1,1]) :
    ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧
      Path Z [(jP,t),(jM,u),(jP,v)] a b ∧ t+u+v = w.time := by
  obtain ⟨t,u,v,ht,hu,hv,hw⟩ := three_labels w h
  refine ⟨t,u,v,ht,hu,hv,D.read hz (w.castAlphabet hc) ?_,?_⟩
  · simp [cast_schedule,hw,Coding.convertWord,hp,hm]
  rw [← Trip.schedule_time,hw]
  simp [Physical.duration,add_assoc]

variable [DecidableEq ι]

def FixedTail (Z : ι → State → State) (jP jM : ι) (w : List (ι × ℝ))
    (a : State) (T : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  w ≠ [] ∧ w.length+3 ≤ n+1 ∧ Path Z w 0 a ∧
    ∀ b ∈ euclidean r, ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧
      Path Z [(jP,t),(jM,u),(jP,v)] a b ∧
      let l := w ++ [(jP,t),(jM,u),(jP,v)]
      Path Z l 0 b ∧ (∀ p ∈ l, 0 < p.2) ∧ changes l ≤ n ∧ Physical.duration l < T

theorem Prefix.fixed {U : ReturnWord F i} (h : Prefix U T n r)
    (D : Coding Z F i.allows) (hz : ∀ j, Continuous (Z j))
    (hp : D.code jP = 1) (hm : D.code jM = -1)
    {w : List (ι × ℝ)} (hw : U.trip.schedule = D.convertWord w) :
    FixedTail Z jP jM w (0,U.e,U.z) T n r := by
  have hl : w.length = U.trip.len := by rw [← Trip.schedule_length,hw,D.convertWord_length]
  have ht : Physical.duration w = U.trip.time := by
    rw [← Trip.schedule_time,hw,D.convertWord_time]
  have hn := h.2.1
  rw [← hl] at hn
  have hu := D.read hz U.trip hw
  refine ⟨List.length_pos_iff.mp (hl.symm ▸ h.1),hn,hu,?_⟩
  intro b hb
  obtain ⟨l,hv,he⟩ := h.2.2 b hb
  obtain ⟨t,u,v,h₁,h₂,h₃,ha,hd⟩ := tail_path D hz hp hm i.end_ok l hv
  have hq := hu.append ha
  refine ⟨t,u,v,h₁,h₂,h₃,ha,hq,hq.positive,?_,?_⟩
  · have hc := changes_le (w ++ [(jP,t),(jM,u),(jP,v)]) (by simp)
    rw [List.length_append] at hc
    change _ ≤ w.length + 3 at hc
    omega
  rw [Physical.duration_append,ht]
  simp only [Physical.duration,add_zero,← add_assoc t,hd]
  exact he

theorem FixedTail.ball {w : List (ι × ℝ)} (h : FixedTail Z jP jM w a T n r) :
    euclidean r ⊆ Physical.reach Z T n := by
  intro b hb
  obtain ⟨t,u,v,_,_,_,_,hh,_,hc,ht⟩ := h.2.2.2 b hb
  exact ⟨_,by simp,hc,ht,hh⟩

end Switching.Two.Paper
