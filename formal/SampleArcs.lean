module
public import MCSSStatementBase

public import SampleFlow
public import TwoTrack

@[expose] public section

/-! A pair (a,b) represents one interval of length a+b, with constant
weight b/(a+b). The additional binary test is exactly a*b=0. -/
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

def control (a b : ℝ) := 2*(b/(a+b))-1
def gen (u : ℝ) : Mat := (1-wt u) • minus + wt u • plus

theorem gen_action (u : ℝ) : evolves (gen u) (act fields u) := by
  intro p
  rw [gen,add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,(matrices p).1,(matrices p).2]
  funext i
  fin_cases i
  · change (1-wt u)*0+wt u*0 = 0
    ring
  all_goals rfl

theorem weighted (hp : 0 < a+b) :
    (a+b) • gen (control a b) = a • minus+b • plus := by
  have he : wt (control a b) = b/(a+b) := by unfold wt control; ring
  rw [gen,he,smul_add,smul_smul,smul_smul,
    show (a+b)*(1-b/(a+b)) = a by field_simp; ring,
    mul_div_cancel₀ _ hp.ne']

def Legal (i : Kind) (w : List (ℝ × ℝ)) :=
  ∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 ∧ i.allows (control e.1 e.2)

theorem legal_end : Legal .ends w ↔
    ∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 ∧ e.1*e.2 = 0 := by
  have he (a b : ℝ) (hab : 0 < a+b) : End (control a b) ↔ a*b = 0 := by
    rw [mul_eq_zero,End,control]
    constructor
    · rintro (h|h)
      · right
        exact (div_eq_zero_iff.mp (by linarith : b/(a+b) = 0)).resolve_right hab.ne'
      · left
        have h₀ := (div_eq_iff hab.ne').mp (by linarith : b/(a+b) = 1)
        linarith
    · rintro (rfl|rfl)
      · right
        simp only [zero_add] at hab ⊢
        rw [div_self hab.ne']
        norm_num
      · left
        simp
  constructor
  · intro h e he'
    obtain ⟨ha,hb,hp,hu⟩ := h e he'
    exact ⟨ha,hb,hp,(he _ _ hp).mp hu⟩
  · intro h e he'
    obtain ⟨ha,hb,hp,hu⟩ := h e he'
    exact ⟨ha,hb,hp,(he _ _ hp).mpr hu⟩

theorem legal_pc : Legal .interval w ↔
    ∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 := by
  constructor
  · intro h e he
    obtain ⟨ha,hb,hp,_⟩ := h e he
    exact ⟨ha,hb,hp⟩
  · intro h e he
    obtain ⟨ha,hb,hp⟩ := h e he
    exact ⟨ha,hb,hp,(convex_segment fields (p := e.2/(e.1+e.2))
      ⟨div_nonneg hb hp.le,(div_le_one hp).mpr (le_add_of_nonneg_left ha)⟩).1⟩

theorem arc (D : Coding W fields i.allows) (hv : v 0 = 1)
    (hp : 0 < a+b) (hu : i.allows (control a b)) :
    (exp (a • minus+b • plus) *ᵥ v) 0 = 1 ∧
    ∃ j, Physical.Segment (W j) (a+b) (state v)
      (state (exp (a • minus+b • plus) *ᵥ v)) := by
  obtain ⟨j,hj⟩ := D.onto _ hu
  rw [← weighted hp]
  have he := gen_action (control a b)
  refine ⟨(he.leading v _).trans hv,j,?_⟩
  rw [D.action,hj]
  exact he.segment hv hp

end Switching.Certificate.Sample
