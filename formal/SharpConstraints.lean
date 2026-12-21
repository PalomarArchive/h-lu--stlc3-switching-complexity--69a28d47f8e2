module
public import MCSSStatementBase

public import SharpFunctions

@[expose] public section

/-! Only three scalar inequalities are needed at a fixed positive scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def momentError (ν : ℝ) (k : ℕ) (i : Kind) (R a b : ℝ) := max
  (2*R*(R^i.α/(1+i.α))-ν*a) (max
  (2*R*(R^i.α-R^i.α/(1+i.α))-ν*(R^i.α-a))
  (2*R*(R^(2*k)/(1+i.α)-R^(2*k)/(2*(k:ℝ)+1))-ν*(R^(i.rem k)*a-b)))

theorem cont_momentError (ν : ℝ) (hk : 4 ≤ k) (i : Kind) :
    Continuous (fun q : State => momentError ν k i q.1 q.2.1 q.2.2) := by
  have h := i.αpos
  have h' := i.rem_pos hk
  unfold momentError
  fun_prop

theorem Shape.constraints (J : Shape F k) (i : Kind) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z R : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → PeakQ J L R w →
      momentError J.ν k i R (w.normA i L) (w.normB k L) ≤ ε := by
  filter_upwards [i.first_test.occupation J he,i.second_test.occupation J he,
    (i.third_test J.order).occupation J he] with L hl hl' hl'' C z R w hw hR
  have h₁ := hl hw hR
  have h₂ := hl' hw hR
  have h₃ := hl'' hw hR
  have hL := hw.pos
  have hx := hR.mem.1
  have hq : Continuous (fun q : State => |q.1|/L) := by fun_prop
  have hc := (Real.continuous_rpow_const i.αpos.le).comp hq
  rw [i.anti_mem hx,w.low_scale i hL] at h₁
  rw [i.anti_mem hx,w.active_sub (f := fun _ => R^i.α) (g := fun q => (|q.1|/L)^i.α)
    continuous_const (cont_low _ _),hw.active_const] at h₂
  rw [w.low_scale i hL] at h₂
  rw [i.anti_mem hx,Kind.antiHigh_eq,
    w.active_sub (f := fun q => R^(i.rem k)*(|q.1|/L)^i.α)
    (g := fun q => (|q.1|/L)^(2*k)) (continuous_const.mul hc) (hq.pow _),
    w.active_mul,w.low_scale i hL,w.high_scale k hL] at h₃
  have h₄ : R^(i.rem k)*(R*(R^i.α/(1+i.α))) = R*(R^(2*k)/(1+i.α)) := by
    rw [← i.rem_mul J.order hx]; ring
  rw [h₄] at h₃
  unfold momentError
  rw [max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hL
    linarith only [h₁]
  · apply le_of_mul_le_mul_left _ hL
    linarith only [h₂]
  · apply le_of_mul_le_mul_left _ hL
    linarith only [h₃]

end Switching.Two
