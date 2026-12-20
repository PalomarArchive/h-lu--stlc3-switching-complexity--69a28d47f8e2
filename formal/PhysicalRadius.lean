import PhysicalFour
import FourLimits
import SharpResults

/-! Physical switch counts, least budgets and open Euclidean balls.
The open ball of the supremal radius itself is covered. This does not
assert accessibility of points on its boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Switching
open Set Filter Metric
open scoped Topology

theorem supremal_ball {S : Set State} (hd : BddAbove (radii S)) :
    euclidean (inradius S) ⊆ S := by
  intro q hq
  let d := Real.sqrt (q.1^2+q.2.1^2+q.2.2^2)
  have hd' : 0 ≤ d := Real.sqrt_nonneg _
  have h₀ : d^2 = q.1^2+q.2.1^2+q.2.2^2 := Real.sq_sqrt (by positivity)
  have h₁ : d < inradius S := by
    apply (pow_lt_pow_iff_left₀ hd' (inradius_nonneg hd) (by decide : 2 ≠ 0)).mp
    rw [h₀]
    exact hq
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (show (radii S).Nonempty from ⟨0,zero_radius _⟩) h₁
  rcases hr with rfl|⟨_,hb⟩
  · exact (hr'.not_ge hd').elim
  apply hb
  exact h₀.ge.trans_lt ((pow_lt_pow_iff_left₀ hd' (hd'.trans hr'.le) (by decide : 2 ≠ 0)).mpr hr')

theorem radius_iff {S : Set State} {r : ℝ} (hd : BddAbove (radii S)) (hr : 0 ≤ r) :
    euclidean r ⊆ S ↔ r ≤ inradius S := by
  constructor
  · intro h
    rcases hr.eq_or_lt with he|he
    · rw [← he]; exact inradius_nonneg hd
    exact inradius_ge hd he h
  intro h q hq
  exact supremal_ball hd (lt_of_lt_of_le hq (pow_le_pow_left₀ hr h 2))

namespace Physical
open Two
variable {ι : Type} {V : ι → State → State} {F : Pair} {C : Alphabet} {T : ℝ}
variable [DecidableEq ι]

def minimum (V : ι → State → State) (T : ℝ) : ℕ :=
  sInf {N : ℕ | (0:State) ∈ interior (reach V T N)}
def radius (V : ι → State → State) (T : ℝ) (N : ℕ) := inradius (reach V T N)
def fullRadius (V : ι → State → State) (T : ℝ) := inradius (all V T)

theorem least (h : Genuine V) (hT : 0 < T) :
    IsLeast {N : ℕ | (0:State) ∈ interior (reach V T N)} (minimum V T) := by
  obtain ⟨N,r,hr,hb⟩ := h.ball T hT
  rw [← h.count] at hb
  exact ⟨Nat.sInf_mem ⟨N,ball_interior hr hb⟩,fun _ hn => Nat.sInf_le hn⟩

theorem budget_iff (h : Genuine V) (hT : 0 < T) (N : ℕ) :
    (0:State) ∈ interior (reach V T N) ↔ minimum V T ≤ N := by
  refine ⟨fun hn => (least h hT).2 hn,?_⟩
  intro hn
  have hm : reach V T (minimum V T) ⊆ reach V T N := by
    rintro q ⟨w,hw,hc,ht,hp⟩
    exact ⟨w,hw,hc.trans hn,ht,hp⟩
  exact interior_mono hm (least h hT).1

theorem Coding.measurements (B : Coding V F C) (hv : ∀ j, Continuous (V j)) :
    minimum V = Two.minimum F C ∧ radius V = Two.radius F C ∧
    fullRadius V = Two.fullRadius F C ∧ all V = allReach F C := by
  have h : all V = allReach F C := by
    funext T
    simp only [all,allReach,B.segments_eq hv]
  exact ⟨by funext T; simp only [minimum,Two.minimum,B.reach_eq hv],
    by funext T N; simp only [radius,Two.radius,B.reach_eq hv],
    by funext T; rw [fullRadius,h,Two.fullRadius],h⟩

theorem four_measurements : minimum field = Four.minimum ∧ radius field = Four.radius ∧
    fullRadius field = Four.fullRadius := by
  refine ⟨?_,?_,?_⟩
  · funext T; simp only [minimum,Four.minimum,four_reach]
  · funext T N; simp only [radius,Four.radius,four_reach]
  · funext T; simp only [fullRadius,all,four_segments,Four.fullRadius]; rfl

end Physical
end Switching
