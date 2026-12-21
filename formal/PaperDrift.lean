module
public import MCSSStatementBase

public import PaperError

@[expose] public section

/-! Relation between velocities in active time and in the common
clock. The numerical inequalities in Bounds are auxiliary margins for
the existing quantitative lemmas. They are proved for each example. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


def velocity (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) :=
  cancelRatio (fun x => g x (ψ x)) (deriv ψ)
def drift (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  velocity g ψ x / (2 - velocity g ψ x)
def multiplier (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  dslope (deriv ψ) 0 x * ((2-velocity g ψ x)/2)

structure Bounds (c ν ν₁ β d : ℝ) : Prop where
  size : c*(2-ν) ∈ Ioo (1:ℝ) 3
  velocity : ν/(2-ν) ∈ Ioo (1/4:ℝ) (3/4)
  derivative : |2*ν₁/(2-ν)^2| ∈ Icc (1/20:ℝ) 9
  weight : 1/8 < β
  gain : 1/8 < d

namespace Data
variable (D : Data g H ψ k c ν ν₁ β d)
include D

theorem active : AnalyticAt ℝ (velocity g ψ) 0 ∧ velocity g ψ 0 = ν ∧
    HasDerivAt (velocity g ψ) ν₁ 0 :=
  ⟨D.speed.analytic,D.speed.at_zero,D.speed.derivative⟩

theorem denom : 0 < 2-velocity g ψ 0 := by
  rw [D.active.2.1]
  linarith [D.signs.2.1.2]

theorem drifts : AnalyticAt ℝ (drift g ψ) 0 ∧ drift g ψ 0 = ν/(2-ν) ∧
    HasDerivAt (drift g ψ) (2*ν₁/(2-ν)^2) 0 := by
  obtain ⟨ha,he,hd⟩ := D.active
  refine ⟨ha.div (analyticAt_const.sub ha) D.denom.ne',by simp [drift,he],?_⟩
  have hh := hd.div (hd.const_sub 2) D.denom.ne'
  rw [he,show ν₁*(2-ν)-ν*(-ν₁)=2*ν₁ by ring] at hh
  exact hh

theorem multipliers :
    AnalyticAt ℝ (multiplier g ψ) 0 ∧ multiplier g ψ 0 = c*(2-ν) := by
  obtain ⟨ha,he,_⟩ := D.active
  have h := D.curve.deriv.choose_spec.dslope_fslope.analyticAt
  constructor
  · unfold multiplier
    exact h.mul ((analyticAt_const.sub ha).div analyticAt_const (by norm_num))
  rw [multiplier,he,dslope_same,D.origin.2.2]
  ring

theorem factorization : ∀ᶠ x in 𝓝 (0:ℝ),
    deriv ψ x = x*multiplier g ψ x*(drift g ψ x+1) ∧
    g x (ψ x)-deriv ψ x = x*multiplier g ψ x*(drift g ψ x-1) := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), 2-velocity g ψ x ≠ 0 :=
    (continuousAt_const.sub D.active.1.continuousAt).eventually_ne D.denom.ne'
  filter_upwards [D.speed.equation,h] with x he hn
  have hd : x*dslope (deriv ψ) 0 x = deriv ψ x := by
    simpa [D.origin.2.1] using sub_smul_dslope (deriv ψ) 0 x
  change g x (ψ x) = velocity g ψ x * deriv ψ x at he
  rw [he,← hd,multiplier,drift]
  constructor <;> field_simp <;> ring
end Data


theorem Normal.horizontal_rates (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ x in 𝓝 (0:ℝ),
      (centered M ψ false (x,0,0)).2.1 = x*multiplier g ψ x*(drift g ψ x+1) ∧
      (centered M ψ true (x,0,0)).2.1 = x*multiplier g ψ x*(drift g ψ x-1) := by
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (N.plane_rates D),D.factorization] with x hx hd
  rw [← hd.1,← hd.2]
  constructor
  · simpa [wt] using congrArg (fun p : State => p.2.1) (hx (-1))
  simpa [wt] using congrArg (fun p : State => p.2.1) (hx 1)

theorem Normal.shape (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) :
    ∃ J : Shape (centered M ψ) k, J.B = multiplier g ψ ∧ J.v = drift g ψ := by
  refine shape_of_slice D.order (fun j => (D.center_smooth N.smooth j).contDiffAt)
    D.multipliers.1.contDiffAt D.drifts.1.contDiffAt (D.multipliers.2.symm ▸ B.size)
    (D.drifts.2.1.symm ▸ B.velocity) D.drifts.2.2 B.derivative.1 B.derivative.2 ?_
    (N.horizontal_rates D) (N.slice D B.weight B.gain)
  obtain ⟨a,b,_,_,he⟩ := N.center_rates D
  filter_upwards [he] with p hp
  constructor
  · simpa using congrArg (fun p : State => p.1) (hp (-1))
  simpa using congrArg (fun p : State => p.1) (hp 1)


theorem Normal.parameters_with_drift (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) :
    ∃ (J : Shape (centered M ψ) k) (A : Jet J),
      J.v = drift g ψ ∧ J.c₀ = c ∧ J.ν = ν ∧ A.ν₁ = ν₁ ∧ A.β = β ∧ A.d = d ∧
      J.k₁ = 2*c*(1-ν) ∧ A.k₂ = 2*c*ν*ν₁ := by
  obtain ⟨J,h₁,h₂⟩ := N.shape D B
  have h₃ : 2-ν ≠ 0 := by linarith [D.signs.2.1.2]
  have h₄ : 2*ν₁/(2-ν)^2 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero D.signs.2.2.1) (pow_ne_zero _ h₃)
  let A : Jet J := ⟨β,d,2*ν₁/(2-ν)^2,D.signs.2.2.2.1,D.signs.2.2.2.2,h₄,
    by rw [h₁]; exact D.multipliers.1.contDiffAt,
    by rw [h₂]; exact D.drifts.1.contDiffAt,
    by rw [h₂]; exact D.drifts.2.2,N.jet_vertical D⟩
  have hp : J.p₀ = 1/(2-ν) := by
    rw [Shape.p₀,h₂,D.drifts.2.1,wt]
    field_simp
    ring
  have hc : J.c₀ = c := by
    rw [Shape.c₀,hp,h₁,D.multipliers.2]
    field_simp
  have hv : J.ν = ν := by
    rw [Shape.ν,hp,h₂,D.drifts.2.1]
    field_simp
  have hd : A.ν₁ = ν₁ := by
    rw [Jet.ν₁,hp]
    change 2*ν₁/(2-ν)^2/(2*(1/(2-ν))^2) = ν₁
    field_simp
  exact ⟨J,A,h₂,hc,hv,hd,rfl,rfl,by rw [J.k₁eq,hc,hv],by rw [A.k₂eq,hc,hv,hd]⟩

theorem Normal.parameters (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) :
    ∃ (J : Shape (centered M ψ) k) (A : Jet J),
      J.c₀ = c ∧ J.ν = ν ∧ A.ν₁ = ν₁ ∧ A.β = β ∧ A.d = d ∧
      J.k₁ = 2*c*(1-ν) ∧ A.k₂ = 2*c*ν*ν₁ := by
  obtain ⟨J,A,_,hs⟩ := N.parameters_with_drift D B
  exact ⟨J,A,hs⟩

end Switching.Two.Paper
