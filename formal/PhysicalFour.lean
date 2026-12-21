module
public import MCSSStatementBase

public import PhysicalCounter
public import FourExact

@[expose] public section

/-! The same closed-interval segment and actual-switch semantics for
the original four polynomial fields, by reuse of the baseline library. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

theorem four_cont (j : Mode) : Continuous (field j) :=
  continuous_iff_continuousAt.mpr fun a => (analytic_field j a).continuousAt

theorem four_segment {j : Mode} :
    Segment (field j) h a b ↔ 0 < h ∧ Arc j h a b := by
  constructor
  · rintro ⟨hh,g,h₀,h₁,hd⟩
    exact ⟨hh,g,h₀,h₁,fun _ ht => (hd _ ht).continuousWithinAt,
      fun _ ht => (hd _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  · rintro ⟨hh,g,h₀,h₁,hc,hd⟩
    exact ⟨hh,g,h₀,h₁,closed_interval (four_cont j) hh hc hd⟩

theorem four_time (w : Word) : duration w = Switching.duration w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    simp only [duration,Switching.duration,ih]

theorem four_path (w : Word) (a b : State) :
    Path field w a b ↔ Positive w ∧ Chain w a b := by
  induction w generalizing a with
  | nil => simp [Path,Positive,Chain]
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    simp only [Path,four_segment,ih,positive_cons,Chain]
    constructor
    · rintro ⟨c,⟨ht,h₁⟩,hp,h₂⟩
      exact ⟨⟨ht,hp⟩,c,h₁,h₂⟩
    · rintro ⟨⟨ht,hp⟩,c,h₁,h₂⟩
      exact ⟨c,⟨ht,h₁⟩,hp,h₂⟩

theorem four_segments (T : ℝ) (N : ℕ) : segments field T N = Switching.reach T N := by
  ext b
  constructor
  · rintro ⟨w,hne,hl,ht,hw⟩
    obtain ⟨hp,hc⟩ := (four_path w _ _).mp hw
    exact ⟨w,hne,hp,hl,(four_time w).symm.trans_lt ht,hc⟩
  · rintro ⟨w,hne,hp,hl,ht,hc⟩
    exact ⟨w,hne,hl,(four_time w).trans_lt ht,(four_path w _ _).mpr ⟨hp,hc⟩⟩

theorem four_reach (T : ℝ) (N : ℕ) : reach field T N = Switching.reach T N :=
  (reach_eq four_cont _ _).trans (four_segments _ _)

theorem four_exact (T : ℝ) (N : ℕ) :
    (0:State) ∈ interior (reach field T N) ↔ 2 ≤ N ∧ 1/Four.D N < T := by
  rw [four_reach,Four.exact_iff]

theorem four : Genuine field := by
  have hs (j : Mode) : ContDiff ℝ 1 (field j) :=
    contDiff_iff_contDiffAt.mpr fun a => (analytic_field j a).contDiffAt
  refine ⟨analytic_field,fun h h' => Path.unique hs h h',reach_eq four_cont,?_,?_,?_,?_⟩
  · intro T hT
    refine ⟨Four.minimum T,?_⟩
    rw [four_segments]
    exact interior_ball (Four.exact_minimum hT).2
  · intro N
    refine ⟨1/((N:ℝ)+1),by positivity,?_⟩
    intro T hT ht z hz
    rw [four_reach]
    intro h
    linarith only [hT,negative_requires_many hz h,(le_div_iff₀ (by positivity)).mp ht]
  · intro T hT
    simp only [all,four_segments]
    exact Switching.stlc T hT
  · simpa only [uniform,four_segments,Switching.UniformBound] using Switching.no_uniform_bound

end Switching.Physical
