import LowReverse

/-! Self-reachability by convention can be removed before applying
Proposition C.1. The statement about steering towards zero follows
by reversing the order of the arcs and the sign of every field. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ} {N k : ℕ}
  {w w' : List (ι × ℝ)}

def Punctured (V : Fields ι E) : Prop :=
  ∀ T > (0:ℝ), insert (0:E) (all V T) ∈ 𝓝 0

def Towards (V : Fields ι E) : Prop :=
  ∀ T > (0:ℝ), ∀ᶠ x in 𝓝 (0:E),
    x = 0 ∨ ∃ w : List (ι × ℝ), w ≠ [] ∧ Physical.duration w < T ∧ Path V w x 0

theorem Towards.punctured (h : Towards V) : Punctured (-V) := by
  intro T hT
  filter_upwards [h T hT] with x hx
  rcases hx with he|⟨w,hn,ht,hp⟩
  · exact Or.inl he
  obtain ⟨v,hl,hv⟩ := hp.reverse.trip
  exact Or.inr ⟨v,by rw [hl,List.length_reverse]; exact List.length_pos_iff.mpr hn,
    hv.trans_lt ((reverse_duration _).trans_lt ht)⟩

theorem Punctured.nonempty [Nontrivial E] (h : Punctured V) : Nonempty ι := by
  have hh : ∀ᶠ x in 𝓝[≠] (0:E), x ∈ all V 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (h 1 zero_lt_one)]
      with x hn hx
    exact (mem_insert_iff.mp hx).resolve_left hn
  obtain ⟨x,w,hl,_⟩ := hh.exists
  cases w with
  | nil => simp [Trip.len] at hl
  | cons i _ _ => exact ⟨i⟩

theorem Punctured.nonempty_words [Nontrivial E] [CompleteSpace E]
    (h : Punctured V) (hV : Regular V) : STLC V := by
  obtain ⟨i⟩ := h.nonempty
  intro T ht
  have he := ((flow_lim (hV i)).eventually (h _ (half_pos ht))).and (flow_back (hV i))
  obtain ⟨r,hr,hb⟩ := box he
  let d := min r (T/4)
  have hd : 0 < d := lt_min hr (by positivity)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [closedBall_mem_nhds (0:E) hr] with x hx
  obtain ⟨hw,ha⟩ := hb (-d) x (by rw [abs_neg,abs_of_pos hd]; exact min_le_left _ _)
    (mem_closedBall_zero_iff.mp hx)
  obtain ⟨s,hs⟩ := ha (neg_neg_of_pos hd)
  have htime : s.h < T/2 := by
    change s.h = - -d at hs
    linarith [show d ≤ T/4 from min_le_right _ _]
  have hh : ∃ w : Trip V 0 (flow (V i) (-d,x)), w.time < T/2 := by
    rcases mem_insert_iff.mp hw with h₀|⟨w,_,h'⟩
    · rw [h₀]
      exact ⟨.nil _,half_pos ht⟩
    exact ⟨w,h'⟩
  obtain ⟨w,hw'⟩ := hh
  obtain ⟨v,hv,hv'⟩ := w.append (single s)
  rw [single_len] at hv
  rw [single_time] at hv'
  exact ⟨v,by omega,by linarith⟩

theorem towards_uniform [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E]
    (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (hV : Regular V) (h : Towards V) :
    ∀ T > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∃ w : List (ι × ℝ),
      w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧
      Physical.changes w ≤ max 5 (Fintype.card ι) - 1 ∧
      0 < Physical.duration w ∧ Physical.duration w < T ∧ Path V w x 0 := by
  have hv : Regular (-V) := fun i => (hV i).neg
  have hh := h.punctured.nonempty_words hv
  intro T ht
  obtain ⟨r,hr,he⟩ := C1_lists hn (-V) hv (by simpa only [← all_reach] using
    (show ∀ t > (0:ℝ), (0:E) ∈ interior (all (-V) t) from hh)) T ht
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨w,hn,hl,hc,_,hp,ht,hw⟩ := he x hx
  exact ⟨w.reverse,by simpa using hn,List.length_reverse.trans_le hl,
    (reverse_changes _).trans_le hc,by rwa [reverse_duration],(reverse_duration _).trans_lt ht,
    by simpa using hw.reverse⟩

end Switching.Low
