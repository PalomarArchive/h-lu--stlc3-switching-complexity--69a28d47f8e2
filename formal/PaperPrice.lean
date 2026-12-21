module
public import MCSSStatementBase

public import PaperApproximation

@[expose] public section

/-! Estimates converting uniform errors into two-sided cost bounds,
in both alphabets and before any summation over a partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}


def profilePrice (β C D : ℝ) := 8*β*(2*C+D)*D
theorem price_pos (hb : 0 < β) (hc : 0 < C) (hd : 0 < D) :
    0 < profilePrice β C D := by unfold profilePrice; positivity

theorem profile_cost (i : Kind) (p : Leg F u a₀ b₀) (hf : Continuous f)
    (hb : 0 < β) (hc : 0 < C) (hd : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hw : 0 ≤ wt u) (ht : wt u*p.h ≤ 8*h) (he : 0 < ε) (he' : ε ≤ 1)
    (hy : p.On (fun q => |q.2.1| ≤ C*L*h^i.degree))
    (hfit : ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-f t| ≤ D*ε*L*h^i.degree) :
    |β*(wt u*p.integral errSq)-β*wt u*(∫ t in (0:ℝ)..p.h, (f t)^2)| ≤
      profilePrice β C D*ε*L^2*h^i.j := by
  have h₀ := leg_energy_error p hf hy hfit
  have h₁ : 2*(C*L*h^i.degree)+D*ε*L*h^i.degree ≤ (2*C+D)*L*h^i.degree := by
    linarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ D*L*h^i.degree by positivity)]
  rw [← mul_assoc β,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hb.le hw)]
  apply (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hb.le hw)).trans
  rw [← mul_assoc,mul_assoc β (wt u)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ht hb.le)
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity) (by positivity)).trans_eq
  rw [Kind.j,pow_succ h i.power,← i.degree_power,pow_mul]
  unfold profilePrice
  ring

def edgePrice (β C K : ℝ) := 8*β*C^2+K
theorem edgePrice_pos (hb : 0 < β) (hk : 0 < K) (C : ℝ) :
    0 < edgePrice β C K := by unfold edgePrice; positivity

theorem edge_cost (i : Kind) (p : Leg F u a₀ b₀)
    (hb : 0 < β) (hk : 0 < K) (hh : 0 < h)
    (hw : 0 ≤ wt u) (ht : wt u*p.h ≤ 8*h) (hz : |z| ≤ L)
    (hy : p.On (fun q => |q.2.1| ≤ C*L*h^i.degree)) :
    |β*(wt u*p.integral errSq)-K*z^2*h^i.j| ≤ edgePrice β C K*L^2*h^i.j := by
  have h₀ := p.integral_le cont_err (r := (C*L*h^i.degree)^2) (fun t hv => by
    dsimp only [errSq]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy t hv) _)
  have h₁ : β*(wt u*p.integral errSq) ≤ 8*β*C^2*L^2*h^i.j := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hw) hb.le).trans
    rw [← mul_assoc (wt u)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) hb.le).trans_eq
    rw [Kind.j,pow_succ h i.power,← i.degree_power,pow_mul]
    ring
  have h₂ : K*z^2*h^i.j ≤ K*L^2*h^i.j := by
    rw [← sq_abs z]
    gcongr
  have hp : 0 ≤ p.integral errSq := p.integral_nonneg (fun _ _ => sq_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (show 0 ≤ β*(wt u*p.integral errSq) by positivity),
    abs_of_nonneg (show 0 ≤ K*z^2*h^i.j by positivity)]
  unfold edgePrice
  linarith only [h₁,h₂]

end Switching.Two.Paper
