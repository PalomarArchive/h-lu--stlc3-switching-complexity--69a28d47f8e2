module
public import MCSSStatementBase

public import PaperTubeClosing
public import PaperFamily
public import PaperQuadData

@[expose] public section

/-! Closing lemma with all constants instantiated. These proofs do
not need the extra numerical bounds used in the order estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}


structure Conclusion (F M : Pair) (ξ : State → State) (κ c β : ℝ) : Prop where
  analytic : Scaled M κ c β (rescaled M κ c β)
  fixed : ∀ a : ℝ, 0 < a →
    endpoint κ c β (symmetric a) = (0,0,-1+2/5*β*(c-κ/2)^2*a^5) ∧
    (minor κ c β a).det = κ*a ∧ 0 < (jac κ c β a (1,2,1)).2.2 ∧
    Function.Bijective (jac κ c β a)
  uniform : ∀ ε : ℝ, 0 < ε → Tube (rescaled M κ c β) ε
  original : ClosingLaw F ξ

theorem conclusion (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    Conclusion F M ξ (2*c*ν) c β := by
  obtain ⟨_,h⟩ := scaled N D
  obtain ⟨hk,hb,hc⟩ := data_parameters D
  exact ⟨canonical h,fun a ha => ⟨endpoint_symmetric _ _ _ a,horizontal_det _ _ _ a,
    vertical_pos hb hc ha,regular hk hb hc ha⟩,fun _ he => tube (canonical h) hk hb hc he,close N D⟩

theorem affine : Conclusion Affine.fields modes back 2 (3/2) (3/2) := by
  convert conclusion affine_normal affine_data using 1
  norm_num

theorem quadratic : Conclusion Quadratic.fields Quad.modes Quad.shift.back 1 1 1 := by
  convert conclusion quadratic_normal quadratic_data using 1
  norm_num

theorem family (k : ℕ) (hk : 4 ≤ k) :
    Conclusion (Family.fields k) (Family.fields k) id 1 1 1 := by
  convert conclusion (family_normal k) (family_data k hk) using 1
  norm_num

end Blowup

end Switching.Two.Paper
