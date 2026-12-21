module
public import MCSSStatementBase

public import FourRegular
public import FourSmall

@[expose] public section

/-! At two switches the last duration is one sided. When this duration
vanishes the corresponding piece is omitted from the positive word. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Three

def gap (i : Bool) (q : State) := sgn i*(q.1-q.2.1)/2

def base (s : ℝ) (q : State) : Word :=
  [((true,true),s/2+du q),((false,false),s/2)]

def point (i : Bool) (s : ℝ) (q : State) :=
  flow (i,!i) (run (base s q) 0) (gap i q)

theorem horizontal (i : Bool) (s : ℝ) (q : State) :
    (point i s q).1 = q.1 ∧ (point i s q).2.1 = q.2.1 := by
  cases i <;> simp [point,base,gap,du,run,flow,sgn] <;> constructor <;> ring

theorem vertical (i : Bool) (s : ℝ) : (point i s 0).2.2 = 1*(s^3-s^5) := by
  simp [point,gap,base,du,run,flow,xCost,yGain,sgn]
  ring

theorem realized {s : ℝ} {q : State} {i : Bool} (hs : 0 < s) (hq : 0 < s/2+du q)
    (hg : 0 ≤ gap i q) (ht : s+du q+gap i q < T) :
    point i s q ∈ reach T 2 := by
  have h : Positive (base s q) := by
    simp [base,Positive,hq,hs]
  rcases hg.eq_or_lt with he|he
  · refine ⟨base s q,List.cons_ne_nil _ _,h,by simp [base],?_,?_⟩
    · simp only [base,duration]
      linarith
    rw [chain_iff h,point,← he,flow_zero]
  have h1 : Positive (base s q ++ [((i,!i),gap i q)]) := positive_append.mpr ⟨h,by simp [Positive,he]⟩
  refine ⟨base s q ++ [((i,!i),gap i q)],by simp,h1,by simp [base],?_,?_⟩
  · simp only [base,duration_append,duration]
    linarith
  rw [chain_iff h1,run_append]
  rfl

theorem one_side (i : Bool) (ht : 1 < T) :
    ∀ᶠ p in 𝓝 (0:State), 0 ≤ gap i p → p ∈ reach T 2 := by
  have h1 : ∀ p : State, Continuous (fun s => (point i s p).2.2) := by
    intro p
    simp only [point,base,run,flow,xCost,yGain]
    fun_prop
  have h2 : ∀ s : ℝ, Continuous (fun p => (point i s p).2.2) := by
    intro s
    simp only [point,base,run,flow,xCost,yGain,du,gap]
    fun_prop
  apply crossing (Z := fun s p => (point i s p).2.2) (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1) ht (vertical _) h1 h2
  intro l r hl _ hr
  have hc : Continuous (fun p => l/2+du p) := by unfold du; fun_prop
  have hc' : Continuous (fun p => r+du p+gap i p) := by unfold du gap; fun_prop
  have h3 : ∀ᶠ p in 𝓝 (0:State), 0 < l/2+du p :=
    (isOpen_lt continuous_const hc).mem_nhds (by simpa [du] using div_pos hl (by norm_num : (0:ℝ)<2))
  have h4 : ∀ᶠ p in 𝓝 (0:State), r+du p+gap i p < T :=
    (isOpen_lt hc' continuous_const).mem_nhds (by simpa [du,gap] using hr)
  filter_upwards [h3,h4] with p h3 h4 hg s hs
  have hh := realized (hl.trans_le hs.1) (by linarith [hs.1]) hg (T := T) (by linarith [hs.2])
  have hq := horizontal i s p
  rw [← hq.1,← hq.2]
  exact hh

end Three

theorem two_suffices (ht : 1 < T) : (0:State) ∈ interior (reach T 2) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Three.one_side true ht,Three.one_side false ht] with p h1 h2
  rcases le_total p.2.1 p.1 with hh|hh
  · exact h1 (by simp [Three.gap,sgn]; linarith)
  exact h2 (by simp [Three.gap,sgn]; linarith)

end Switching.Four
