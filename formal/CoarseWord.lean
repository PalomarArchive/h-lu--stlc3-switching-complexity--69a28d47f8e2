module
public import MCSSStatementBase

public import CoarseLeg

@[expose] public section

/-! A cost bound for every horizontal return, with arbitrary terminal
transverse and vertical coordinates. The proof uses support inequalities
at all nodes of the word, counting only its active pieces. -/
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

namespace Flat
variable (hf : Flat J)
include hf

theorem support (i : Kind) {s : Leg F u a b} (hu : i.allows u)
    (hs : s.On (fun q => ‖q‖ ≤ J.r)) (hx : s.On (fun q => |q.1| ≤ r))
    (ht : J.M*s.h ≤ 1) (ht' : s.h ≤ 1) (hl : 0 ≤ d) :
    d^i.power*(b.1^3-a.1^3) ≤
      3*10^33*(wt u*s.integral errSq) + 3*r^2*d^(i.power+1)*liveCharge u := by
  have hpc := i.pc hu
  have hq := mul_nonneg (wt_mem hpc).1 s.en_nonneg
  by_cases hab : b.1 ≤ a.1
  · have hc : b.1^3 ≤ a.1^3 := (show Odd 3 by decide).strictMono_pow.monotone hab
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc)).trans (by positivity)
  have ha := (not_le.mp hab).le
  have hu' : 0 < u := by
    by_contra! h
    linarith [J.ray_end hpc hs,mul_nonpos_of_nonpos_of_nonneg h s.pos.le]
  rw [(charge_iff hpc).mpr (by unfold wt; linarith),Nat.cast_one,mul_one]
  by_cases hb : b.1-a.1 ≤ d
  · have hh := (Shape.cubic ha hx.left hx.right).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [pow_succ d]
    linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hl i.power),hq]
  have H := hf.rising i hu hs ht ht' hu'
  have hh := Shape.cubic ha (le_max_left |a.1| |b.1|) (le_max_right |a.1| |b.1|)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (not_le.mp hb).le i.power)
    (mul_nonneg (sq_nonneg s.rad) (sub_nonneg.mpr ha))
  rw [Kind.j,pow_succ (b.1-a.1)] at H
  unfold Leg.rad at H hm
  linarith only [H,hm,mul_le_mul_of_nonneg_left hh (pow_nonneg hl i.power),
    show 0 ≤ r^2*d^(i.power+1) by positivity]

theorem telescope (i : Kind) (w : Trip F i.allows a b)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hx : w.On (fun q => |q.1| ≤ r))
    (ht : J.M*w.time ≤ 1) (ht' : w.time ≤ 1) (hl : 0 ≤ d) :
    let K := 3*10^33*w.energy+3*r^2*d^(i.power+1)*w.liveCount
    d^i.power*(b.1^3-a.1^3) ≤ K ∧
    w.Nodes (fun q => d^i.power*b.1^3-K ≤ d^i.power*q.1^3 ∧
      d^i.power*q.1^3 ≤ d^i.power*a.1^3+K) := by
  dsimp only
  induction w with
  | nil => simp [Trip.energy,Trip.active,Trip.total,Trip.liveCount,Trip.Nodes]
  | @cons a c b u hu s w ih =>
    rw [Trip.On] at hs hx
    rw [Trip.time] at ht ht'
    have hm := J.Mpos
    have h₁ := hf.support i hu hs.1 hx.1
      (by linarith [mul_nonneg hm.le w.nonneg]) (by linarith [w.nonneg]) hl
    obtain ⟨h₂,h₃⟩ := ih hs.2 hx.2
      (by linarith [mul_pos hm s.pos]) (by linarith [s.pos])
    rw [Trip.energy,Trip.active_cons,← Trip.energy,Trip.liveCount,Nat.cast_add,Trip.Nodes]
    have h₄ := mul_nonneg (wt_mem (i.pc hu)).1 s.en_nonneg
    have h₅ : 0 ≤ r^2*d^(i.power+1)*liveCharge u := by positivity
    refine ⟨by linarith only [h₁,h₂],⟨by linarith only [h₁,h₂],?_⟩,?_⟩
    · have hw := w.en_nonneg i.pc
      exact le_add_of_nonneg_right (by positivity)
    · exact h₃.imp fun q h =>
        ⟨by linarith only [h.1,h₄,h₅],by linarith only [h.2,h₁]⟩

end Flat

end Switching.Two
