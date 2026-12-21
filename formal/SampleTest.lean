module
public import MCSSStatementBase

public import SamplePath

@[expose] public section

/-! The real-valued hypotheses checked by interval arithmetic on the
reproduction page. The numerical production of enclosures is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

open Two Two.Affine Physical
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}

variable {M : Op} {U : Entries}
variable {R : Entries}

structure Test (w : List (ℝ × ℝ)) (p : State) (r : ℝ) (R U : Entries) : Prop where
  radius : 0 < r
  positive_box : ∀ i, r < Certificate.row i p
  budget : time w + (total p + 3*r) < 2*time w
  enclosure : ∀ t ∈ closedBall p r, ∀ j k, |(if j = k then 1 else 0) -
    ∑ d, R j d * Certificate.row d (jacobian (start w) t k)| ≤ U j k
  correction : ∀ j, |∑ d, R j d * Certificate.row d (endpoint (start w) p)| / r +
      (∑ k, U j k) < 1

def size (w : List (ℝ × ℝ)) (p : State) (r : ℝ) (R U : Entries) :=
  cover (endpoint (start w)) (asOp R) p r U

namespace Test

theorem checked (h : Test w p r R U) : Check (endpoint (start w)) (asOp R) p r U := by
  refine ⟨h.radius,fun t _ => (analytic_endpoint _ t).differentiableAt,?_,?_⟩
  · intro t ht j k
    rw [residual]
    exact h.enclosure t ht j k
  · intro j
    rw [asOp_apply]
    exact h.correction j

theorem live (h : Test w p r R U) (ht : t ∈ closedBall p r) :
    positive t ∧ time w + total t < 2*time w ∧
    Function.Bijective (fderiv ℝ (endpoint (start w)) t) := by
  obtain ⟨h₁,h₂⟩ := cube ht h.positive_box
  exact ⟨h₁,(add_le_add_right h₂ _).trans_lt h.budget,(h.checked.regular ht).2.2⟩

theorem regular_return (h : Test w p r R U) :
    ∃ t ∈ ball p r, positive t ∧ time w + total t < 2*time w ∧
      endpoint (start w) t = 0 ∧ Function.Bijective (fderiv ℝ (endpoint (start w)) t) ∧
      ∀ x ∈ closedBall p r, endpoint (start w) x = 0 → x = t := by
  obtain ⟨t,ht,he,hd,hu⟩ := h.checked.returning
  obtain ⟨h₁,h₂,_⟩ := h.live (ball_subset_closedBall ht)
  exact ⟨t,ht,h₁,h₂,he,hd,hu⟩

theorem physical (D : Coding W fields i.allows) (g : Legal i w) (h : Test w p r R U) :
    0 < size w p r R U ∧
    ∃ (l : List (ι × ℝ)) (j k : ι), Physical.Path W l 0 (state (start w)) ∧
      l.length = (net w).length ∧ Physical.duration l = time w ∧
      W j = fields true ∧ W k = fields false ∧
      ∀ q : State, ‖q‖ ≤ size w p r R U →
      ∃ t ∈ ball p r, positive t ∧ endpoint (start w) t = q ∧
        Function.Bijective (fderiv ℝ (endpoint (start w)) t) ∧
        Physical.Path W (l ++ final j k t) 0 q ∧
        (l ++ final j k t).length = (net w).length+3 ∧
        Physical.duration (l ++ final j k t) < 2*time w := by
  obtain ⟨l,j,k,hl,hn,ht,hj,hk,hh⟩ := g.physical D
  refine ⟨h.checked.positive,l,j,k,hl,hn,ht,hj,hk,?_⟩
  intro q hq
  obtain ⟨t,h₀,h₁,h₂,_⟩ := h.checked.solve hq
  obtain ⟨h₃,h₄,_⟩ := h.live (ball_subset_closedBall h₀)
  obtain ⟨h₅,h₆⟩ := length_time l j k t
  exact ⟨t,h₀,h₃,h₁,h₂,h₁ ▸ hh t h₃,by rw [h₅,hn],by rw [h₆,ht]; exact h₄⟩

theorem result (D : Coding W fields i.allows) (g : Legal i w) (h : Test w p r R U) :
    0 < size w p r R U ∧ closedBall 0 (size w p r R U) ⊆
      Physical.segments W (2*time w) ((net w).length-1+3) := by
  obtain ⟨h₀,l,j,k,_,_,_,_,_,h₁⟩ := h.physical D g
  refine ⟨h₀,?_⟩
  intro q hq
  rw [mem_closedBall,dist_zero_right] at hq
  obtain ⟨t,_,_,_,_,hp,hn,ht⟩ := h₁ q hq
  exact ⟨l ++ final j k t, List.length_pos_iff.mp (by omega),by omega,ht,hp⟩

end Test


theorem Test.binary (h : Test w p r R U)
    (g : ∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 ∧ e.1*e.2 = 0) :
    0 < size w p r R U ∧ closedBall 0 (size w p r R U) ⊆
      Physical.segments fields (2*time w) ((net w).length-1+3) :=
  h.result (i := .ends) (discrete fields) (legal_end.mpr g)

theorem Test.mixtures (h : Test w p r R U)
    (g : ∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2) :
    0 < size w p r R U ∧ closedBall 0 (size w p r R U) ⊆
      Physical.segments (blend fields) (2*time w) ((net w).length-1+3) :=
  h.result (i := .interval) (interval fields) (legal_pc.mpr g)

end Switching.Certificate.Sample
