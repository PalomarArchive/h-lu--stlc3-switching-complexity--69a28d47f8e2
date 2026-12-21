module
public import MCSSStatementBase

public import ReducedSequence

@[expose] public section

/-! The two estimates hold on the submitted schedules, including arbitrary
positive subdivisions of any piece. Only genuine changes count toward N. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric MeasureTheory Physical
open scoped Topology
variable {F : Pair} {i : Kind} {k : ℕ}
  {J : Shape F k} {S U : NegativeWords F i} {N : ℕ → ℕ} {T E : ℕ → ℝ}
  {β a ν : ℝ}
open Paper
variable {c ν₁ : ℝ}

















theorem any_cuts (J : Shape F k) (h : Moments41 F k ν ∧ Local42 F k c ν ν₁ β) :
    AnyCuts F k c ν ν₁ β := by
  intro i S
  obtain ⟨U,hu⟩ := pack_sequence J S
  obtain ⟨σ,hσ,Q,hq,h₀,h₁,hL,hm,hA,hB,hp⟩ := h.1 i U
  refine ⟨⟨σ,hσ,Q,hq,h₀,h₁,hL,?_,hA,hB,?_⟩,(h.2 i S).1,?_⟩
  · intro p he
    exact (hm p he).congr' ((hσ.tendsto_atTop.eventually (hu.moments J)).mono fun _ hn => hn p he)
  · exact fun N T hb => hp N T ((hu.sub hσ).finite hb)
  intro N T E a hb hE ha
  rw [← liminf_congr (hu.cost E)]
  apply h.2.of_budget J.order (hu.finite hb) (hu.scalar J hE)
  exact ha.congr' ((hu.moments J).mono fun _ hn => (hn _ i.αpos).symm)

theorem affine_cuts :
    AnyCuts (centered Affine.Flow.modes Affine.Flow.ψ) 4 (3/2) (2/3) (-17/3) (3/2) := by
  obtain ⟨J,_⟩ := affine_trace
  exact any_cuts J affine_moments

theorem quadratic_cuts :
    AnyCuts (centered Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1 := by
  obtain ⟨J,_⟩ := quadratic_trace
  exact any_cuts J quadratic_moments

theorem family_cuts (k : ℕ) (hk : 4 ≤ k) :
    AnyCuts (centered (Family.fields k) Poly.ψ) k 1 (1/2) (1/2) 1 := by
  obtain ⟨J,_⟩ := family_trace k hk
  exact any_cuts J (family_moments k hk)

end Switching.Two.Reduction
