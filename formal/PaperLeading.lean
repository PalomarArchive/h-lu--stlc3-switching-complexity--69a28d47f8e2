module
public import MCSSStatementBase

public import PaperDiscardWord

@[expose] public section

/-! Normalized coefficients of the first and second derivatives.
The value at x = 0 uses the removable slope of the stationary curve. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection


def lead (c ν ν₁ : ℝ) (i : Kind) := unitPrice i (2*c*(ν-1)) (2*c*ν*ν₁)
def divisor (i : Kind) := unitPrice i 12 720

def principal (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (i : Kind) (p : State) :=
  p.2.1*dslope (deriv ψ) 0 p.1*
    unitPrice i (velocity g ψ p.1-1) (p.2.2*deriv (velocity g ψ) p.1)

def term (i : Kind) (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (b t : ℝ) :=
  unitPrice i (weightedRate g ψ X E b t) (weightedSecond g ψ X E b t)

def Pick (i : Kind) (g : ℝ → ℝ → ℝ) (ψ X : ℝ → ℝ) (ν ζ L h b : ℝ) :=
  match i with
  | .ends => b = 1
  | .interval => Matching g ψ X ν ζ L h b

theorem lead_ne (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) : lead c ν ν₁ i ≠ 0 := by
  have hc := D₀.signs.1
  have hv := D₀.signs.2.1
  have h₁ := D₀.signs.2.2.1
  cases i
  · exact mul_ne_zero (mul_pos two_pos hc).ne' (sub_ne_zero.mpr hv.2.ne)
  exact mul_ne_zero (mul_pos (mul_pos two_pos hc) hv.1).ne' h₁

theorem divisor_pos (i : Kind) : 0 < divisor i := by cases i <;> norm_num [divisor,unitPrice]

theorem price_eq (c ν ν₁ β : ℝ) (i : Kind) :
    price c ν ν₁ β i = β*(lead c ν ν₁ i)^2/divisor i := by
  cases i <;> simp only [price,lead,divisor,unitPrice]
  ring

theorem principal_near (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y z : ℝ, |x| ≤ r → |y-1| ≤ r → |z-ν| ≤ r →
      |principal g ψ i (x,y,z)-lead c ν ν₁ i| ≤ ε := by
  have hx : ContinuousAt (fun p : State => p.1) (0,1,ν) := continuousAt_fst
  have hd := D₀.curve.deriv.choose_spec.dslope_fslope.continuousAt
  have hv := D₀.active.1
  have h : ContinuousAt (principal g ψ i) (0,1,ν) := by
    have h₁ := (continuousAt_fst.comp continuousAt_snd).mul
      (hd.comp (f := fun p : State => p.1) hx)
    apply h₁.mul
    cases i
    · exact (hv.continuousAt.comp (f := fun p : State => p.1) hx).sub continuousAt_const
    · have hh : ContinuousAt (deriv (velocity g ψ)) 0 := hv.deriv.continuousAt
      have h₁' : ContinuousAt (fun p : State => deriv (velocity g ψ) p.1) (0,1,ν) :=
        ContinuousAt.comp (g := deriv (velocity g ψ)) (f := fun p : State => p.1) hh hx
      exact (continuousAt_snd.comp continuousAt_snd).mul h₁'
  have h₀ : principal g ψ i (0,1,ν) = lead c ν ν₁ i := by
    cases i <;> simp only [principal,unitPrice,lead,dslope_same,D₀.origin.2.2,D₀.active.2.1,
      D₀.active.2.2.deriv] <;> ring
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (h.eventually (closedBall_mem_nhds _ he))
  refine ⟨r,hr,?_⟩
  intro x y z hx hy hz
  rw [← h₀,← Real.dist_eq]
  apply hb
  rw [mem_closedBall,dist_eq_norm]
  exact box.mpr ⟨by simpa using hx,hy,hz⟩

theorem Pick.speed (h : Pick i g ψ X ν ζ L h b) (hν : ν < 1) :
    ν/2 ≤ b := by
  cases i with
  | ends => change b = 1 at h; linarith
  | interval => exact (show Matching g ψ X ν ζ L _ b from h).1

end Selection

end Switching.Two.Paper
