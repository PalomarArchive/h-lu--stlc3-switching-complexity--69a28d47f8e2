module
public import MCSSStatementBase

public import FourGroupEquality

@[expose] public section

/-! One sign change forces a tent. This supplies the gain in the
converse direction of the characterization of maximizing words. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def sameSign (i : Bool) (w : Word) : Prop := ∀ d ∈ w, d.1.2 = i

theorem no_change (h : (tally d w x).mixed.length = 0) : sameSign d.1.2 (d::w) := by
  induction w generalizing d x with
  | nil => simp [sameSign]
  | cons e w ih =>
    have hm := ((tally e w (x+sx d*d.2)).add_turn (R d x) d.1.2 e.1.2).2.2.2.2
    rw [tally,hm] at h
    by_cases he : d.1.2 = e.1.2
    · rw [ite_eq_left he,add_zero] at h
      rw [sameSign,List.forall_mem_cons,he]
      exact ⟨rfl,ih h⟩
    rw [ite_eq_right he] at h
    omega

theorem one_change (h : (tally d w x).mixed.length = 1) :
    ∃ u v : Word, d::w = u++v ∧ sameSign d.1.2 u ∧ sameSign (!d.1.2) v := by
  induction w generalizing d x with
  | nil => simp [tally] at h
  | cons e w ih =>
    have hm := ((tally e w (x+sx d*d.2)).add_turn (R d x) d.1.2 e.1.2).2.2.2.2
    rw [tally,hm] at h
    by_cases he : d.1.2 = e.1.2
    · rw [ite_eq_left he,add_zero] at h
      obtain ⟨u,v,h₀,h₁,h₂⟩ := ih h
      refine ⟨d::u,v,by rw [h₀,List.cons_append],?_,he.symm ▸ h₂⟩
      rw [sameSign,List.forall_mem_cons,he]
      exact ⟨rfl,h₁⟩
    rw [ite_eq_right he,Nat.add_right_cancel_iff] at h
    have h₀ : (!d.1.2) = e.1.2 := by
      cases i : d.1.2 <;> cases j : e.1.2 <;> simp [i,j] at he ⊢
    exact ⟨[d],e::w,rfl,by simp [sameSign],h₀.symm ▸ no_change h⟩

theorem straight {i : Bool} (h : sameSign i w) (y : ℝ) :
    Y w y = y+sgn i*duration w ∧ gain w y = yGain i y (duration w) := by
  induction w generalizing y with
  | nil => simp [Y,gain,duration,yGain]
  | cons d w ih =>
    rw [sameSign,List.forall_mem_cons] at h
    obtain ⟨hy,hg⟩ := ih h.2 (y+sgn i*d.2)
    rw [Y,gain,duration,sy,h.1,hy,hg]
    unfold yGain
    constructor <;> ring

theorem tent (h : (tally d w 0).mixed.length = 1) (hy : Y (d::w) 0 = 0) :
    gain (d::w) 0 = duration (d::w)^5 := by
  obtain ⟨u,v,he,h₁,h₂⟩ := one_change h
  obtain ⟨ha,hb⟩ := straight h₁ 0
  obtain ⟨hc,hd⟩ := straight h₂ (0+sgn d.1.2*duration u)
  rw [he,Y_append,ha,hc,sgn_flip] at hy
  rw [he,gain_append,duration_append,ha,hb,hd,yGain,yGain,sgn_flip,hy]
  have h₀ : duration u = duration v := by
    cases i : d.1.2 <;> norm_num [i,sgn] at hy <;> linarith
  rw [h₀]
  cases i : d.1.2 <;> norm_num [sgn] <;> ring


theorem uniform_if {l : List ℝ} (h : l = List.replicate l.length (l.sum/l.length)) :
    uniform l := (List.eq_replicate_iff.mp h).2

theorem Parts.Valid.of_template {G : Parts} (g : G.Valid N) (ht : G.template N t) :
    G.balancedTurns := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  have hm : G.M = 1 := by simp [Parts.M,h₁]
  have hr : G.R₀ = P (N-1) := by
    have h := g.budget.2.mpr ⟨hm,h₂⟩
    have h' : effective N = 1+P (N-1) := rfl
    linarith only [hm,h,h']
  refine ⟨hm,h₂,?_,?_,?_,?_⟩
  · rw [Parts.proportional,hr,hm,h₁,List.sum_singleton,h₃,h₄]
    ring
  · apply uniform_if
    rw [h₃]
    exact h₅
  · apply uniform_if
    rw [h₄]
    exact h₆
  simp [uniform,h₁]

theorem realizes (he : Even w.length) (hs : d.1.2 ≠ (last d w).1.2)
    (hh : High d w 0) (hx : X (d::w) 0 = 0) (hy : Y (d::w) 0 = 0)
    (hp : (tally d w 0).template w.length (duration (d::w))) :
    gain (d::w) 0 = duration (d::w) ^ 5 ∧
    duration (d::w)^3/(effective w.length)^2 = cost (d::w) 0 :=
  ⟨tent (by rw [hp.1,List.length_singleton]) hy,(grouped he hs hh hx hy).2.1.mpr
    ((Parts.valid he hs hh hx hy).of_template hp)⟩

end Groups

end Switching.Four
