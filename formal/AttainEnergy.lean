module
public import MCSSStatementBase

public import AttainShot

@[expose] public section

/-! Upper energy cost on a shot. The bound on an exceptional cell is
paid only at block boundaries and is independent of the mesh size. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


theorem Leg.model_compare (p : Leg F u a b) {f : ℝ → ℝ} (hf : Continuous f)
    (hh : p.On (fun q => |q.2.1| ≤ M))
    (he : ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-f t| ≤ ε) :
    p.integral errSq ≤ (∫ t in (0:ℝ)..p.h, (f t)^2)+p.h*(2*M*ε) := by
  have hc : Continuous (fun t => (f t)^2) := hf.pow 2
  have hb (t : ℝ) (ht : t ∈ Icc 0 p.h) : errSq (p.g t) ≤ (f t)^2+2*M*ε := by
    have h₁ := mul_le_mul (hh _ ht) (he _ ht) (abs_nonneg _) ((abs_nonneg _).trans (hh _ ht))
    rw [← abs_mul] at h₁
    unfold errSq
    linarith only [(le_abs_self _).trans h₁,sq_nonneg ((p.g t).2.1-f t)]
  have h := intervalIntegral.integral_mono_on p.pos.le (p.integrable cont_err)
    ((hc.add continuous_const).intervalIntegrable _ _) hb
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (intervalIntegrable_const),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact h

namespace Jet
variable (A : Jet J)
def initialCost (i : Kind) := A.K i*(1/J.ν)^i.j
def boundaryCost (i : Kind) := 8*A.β*(A.errCap i)^2
def modelError (i : Kind) := 16*A.β*A.errCap i+A.K i

theorem initial_pos (i : Kind) : 0 < A.initialCost i :=
  mul_pos (A.Kpos i) (pow_pos (one_div_pos.mpr J.νpos) _)
theorem boundary_pos (i : Kind) : 0 < A.boundaryCost i := by
  have := A.err_pos i; have := A.βpos; unfold boundaryCost; positivity
theorem error_pos (i : Kind) : 0 < A.modelError i := by
  have := A.err_pos i; have := A.βpos; have := A.Kpos i; unfold modelError; positivity
end Jet

namespace Shot
variable (p : Shot A i H R d δ a z)

theorem err (hc : Cell R d a.1) : p.p.On (fun q => |q.2.1| ≤ A.errCap i*R*d^i.degree) := by
  apply p.inheritOn
  apply p.tube.imp
  intro q hq
  rw [mul_assoc]
  exact hq.e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc.radius (pow_pos hc.step _).le) (A.err_pos i).le)

theorem cost_eq : A.β*p.w.energy = A.β*wt p.s*p.p.integral errSq := by
  rw [Trip.energy,p.active,mul_assoc]

theorem coarse (hc : Cell R d a.1) :
    A.β*p.w.energy ≤ A.boundaryCost i*R^2*d^i.j := by
  have hw := (wt_mem p.pc).1
  have hb := A.βpos
  have hd := hc.step
  have he := p.p.integral_le cont_err (r := (A.errCap i*R*d^i.degree)^2)
    (fun _ ht => by
      dsimp only [errSq]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (p.err hc _ ht) _)
  rw [p.cost_eq]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [mul_assoc,← mul_assoc (wt p.s),p.mass,Jet.boundaryCost,Kind.j,pow_succ d i.power,mul_pow,mul_pow,
    ← pow_mul,i.degree_power]
  linarith only [mul_le_mul_of_nonneg_right p.speed.factor
    (show 0 ≤ A.β*d*(A.errCap i)^2*R^2*d^i.power by positivity)]

theorem sharp (hc : Cell R d a.1) (hd : 0 < η) (hδ : δ ≤ η)
    (ha : a.2.1 = A.mark i a.1 d) (hz : z = A.mark i (a.1+d) d)
    (hv : |(activeFactor p.u)^i.j-(1/J.ν)^i.j| ≤ η) :
    A.β*p.w.energy ≤ (A.initialCost i*a.1^2+A.modelError i*η*R^2)*d^i.j := by
  have hg := hc.step
  have hw := (wt_mem p.pc).1
  have hb := A.βpos
  have hk := A.Kpos i
  have hq := A.err_pos i
  have hR := hc.positive.trans_le hc.radius
  have he := p.p.model_compare p.cont (p.err hc) (ε := η*R*d^i.degree)
    (fun _ ht => (p.good ha hz _ ht).trans (by gcongr))
  rw [p.cost_eq]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [mul_add,p.cost,mul_assoc A.β (wt p.s),← mul_assoc (wt p.s),p.mass]
  have h₁ : A.β*(activeFactor p.u*d*(2*(A.errCap i*R*d^i.degree)*(η*R*d^i.degree))) ≤
      16*A.β*A.errCap i*η*R^2*d^i.j := by
    rw [Kind.j,pow_succ d i.power,← i.degree_power,pow_mul]
    linarith only [mul_le_mul_of_nonneg_right p.speed.factor
      (show 0 ≤ A.β*d*A.errCap i*η*R^2*(d^i.degree)^2 by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2
    (show 0 ≤ A.K i*a.1^2*d^i.j by positivity)
  have h₃ : a.1^2 ≤ R^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc.low _
  rw [Jet.initialCost,Jet.modelError]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ A.K i*η*d^i.j by positivity)]
end Shot

end Switching.Two
