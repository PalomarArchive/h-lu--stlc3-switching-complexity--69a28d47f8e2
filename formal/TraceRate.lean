module
public import MCSSStatementBase

public import TraceSqrt

@[expose] public section

/-! Uniform asymptotic Lipschitz estimate on the entire active trace.
The error due to the regularization is removed after the scale limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

namespace Shape
variable (J : Shape F k)

theorem trace_regular (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → ∀ {s t q q'}, w.Trace s q → w.Trace t q' →
      |regular unitTest δ J.cover (J.scaleY L q)-regular unitTest δ J.cover (J.scaleY L q')|
        ≤ J.ν*|s/L-t/L|+ε := by
  obtain ⟨M,hM,h⟩ := unit_moment.pointwise J hδ (show 0 < ε/4 by positivity)
  have h₀ := J.cpos
  have hcap := J.cap_pos
  have hk := J.order
  filter_upwards [h,small_pow (M*J.cap) (show 0 < ε/2*J.c₀^2 by positivity)
    (show 5 < 2*k+1 by omega)] with L hh hpow C z w hw s t q q' hs ht
  have hL := hw.pos
  have hK : 0 ≤ M/(J.c₀^2*L^4) := by positivity
  have h₁ := ((J.alongY L).comp (unit_moment.diff hδ J.cover)).const_mul L
  have h₂ := h₁.trace (ν := J.ν) hw.pc (hw.tube.imp (fun a ha u hu => by
    simpa only [unitTest,mul_one] using
      hh _ ⟨J.cover_pos.le,le_rfl⟩ a ha (ha.Q hL) u (hw.pc hu)))
    (show 0 ≤ ε/4 by positivity) hK hs ht
  have h₃ : M/(J.c₀^2*L^4)*w.energy ≤ ε/2*L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hpow,mul_le_mul_of_nonneg_left hw.energy hM.le]
  rw [hw.time,← mul_sub,abs_mul,abs_of_pos hL] at h₂
  rw [← sub_div,abs_div,abs_of_pos hL]
  apply le_of_mul_le_mul_right _ hL
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hL.ne']
  linarith only [h₂,h₃]

theorem trace_Q (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → ∀ {s t q q'}, w.Trace s q → w.Trace t q' →
      |J.scaleQ L q-J.scaleQ L q'| ≤ J.ν*|s/L-t/L|+ε := by
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [J.trace_regular hδ (half_pos he)] with L hl C z w hw s t q q' hs ht
  exact (truncated_gap hδ J.cover _ _).trans (by linarith only [hl hw hs ht])
end Shape

end Switching.Two
