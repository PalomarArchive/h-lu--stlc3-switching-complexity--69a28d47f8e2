module
public import MCSSStatementBase

public import PaperLimitTube

@[expose] public section

/-! The actual scaled fields at all nonzero scales, extended through
zero. This choice allows reversing the spatial and temporal dilations
without any restrictions on the intermediate scaled points. -/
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

open Variation
variable {R : ℝ → Pair} {j : Bool}


def rescaled (M : Pair) (κ c β s : ℝ) : Pair :=
  if s = 0 then model κ c β else fun j p => adjust s⁻¹ (M j (dilation (s,p)))

theorem adjust_inv (hs : s ≠ 0) (p : State) : adjust s⁻¹ (adjust s p) = p := by
  simp [adjust,hs]

theorem rescaled_eq (M : Pair) (κ c β : ℝ) (hs : s ≠ 0) (u : ℝ) (p : State) :
    act M u (dilation (s,p)) = adjust s (act (rescaled M κ c β s) u p) := by
  rw [rescaled,ite_eq_right hs]
  have he : adjust s (adjust s⁻¹ (act M u (dilation (s,p)))) =
      act M u (dilation (s,p)) := by simpa using adjust_inv (inv_ne_zero hs) (act M u (dilation (s,p)))
  rw [← he]
  congr 1
  ext <;> simp [adjust,act] <;> ring

theorem canonical (H : Scaled M κ c β R) :
    Scaled M κ c β (rescaled M κ c β) := by
  refine ⟨by simp [rescaled],?_⟩
  intro p
  have he : ∀ᶠ q in 𝓝 ((0:ℝ),p), ∀ j,
      rescaled M κ c β q.1 j q.2 = R q.1 j q.2 := by
    filter_upwards [(H.2 p).2] with q hq j
    by_cases hs : q.1 = 0
    · simp [hs,rescaled,H.1]
    have hm := hq (pole j)
    rw [pole_act,pole_act] at hm
    rw [rescaled,ite_eq_right hs]
    change adjust q.1⁻¹ (M j (dilation q)) = _
    rw [hm,adjust_inv hs]
  refine ⟨fun j => ((H.2 p).1 j).congr (he.mono fun _ hh => (hh j).symm),?_⟩
  filter_upwards [(H.2 p).2,he] with q hq hq' u
  rw [hq]
  simp only [act,hq']

theorem data_parameters (D : Data g H ψ k c ν ν₁ β d) :
    0 < 2*c*ν ∧ 0 < β ∧ (2*c*ν)/2 < c := by
  obtain ⟨hc,hv,_,hb,_⟩ := D.signs
  exact ⟨mul_pos (mul_pos zero_lt_two hc) hv.1,hb,by linarith only [mul_lt_mul_of_pos_left hv.2 hc]⟩

theorem scaled_tube (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    {ε : ℝ} (he : 0 < ε) :
    Tube (rescaled M (2*c*ν) c β) ε := by
  obtain ⟨R,hR⟩ := scaled N D
  obtain ⟨hk,hb,hc⟩ := data_parameters D
  exact tube (canonical hR) hk hb hc he

end Blowup

end Switching.Two.Paper
