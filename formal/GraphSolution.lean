module
public import MCSSStatementBase

public import GraphPlane

@[expose] public section

/-! The analytic minus-invariant graph and its exact equation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


def solution (p : Plane) := (state (xy_tangent.inv p)).2.2
def point (p : Plane) (z : ℝ) : State := (p.1,p.2-p.1^2/2,z)
def residual (j : Bool) (U : Plane → ℝ) (p : Plane) :=
  let q := point p (U p)
  Z j q - (fields j q).1*dx U p - G j q*de U p

theorem solution_analytic : AnalyticAt ℝ solution 0 :=
  (pz.analyticAt _).comp ((state_analytic _).comp xy_tangent.inverse_analytic)

@[simp] theorem solution_zero : solution 0 = 0 := by simp [solution]

theorem point_image (p : Plane) : point (xy p) (state p).2.2 = state p := by
  simp [xy,Y,point]

theorem solution_left :
    ∀ᶠ p in 𝓝 (0:Plane), solution (xy p) = (state p).2.2 := by
  filter_upwards [xy_tangent.left] with p hp
  rw [solution,hp]

theorem solution_right :
    ∀ᶠ p in 𝓝 (0:Plane), point p (solution p) = state (xy_tangent.inv p) := by
  filter_upwards [xy_tangent.right] with p hp
  have h := point_image (xy_tangent.inv p)
  rw [hp] at h
  exact h

theorem initial : ∀ᶠ η in 𝓝 (0:ℝ), solution (0,η) = f η := by
  have ht : Tendsto (fun η : ℝ => ((0,η) : Plane)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually solution_left] with η h
  have hs : state (0,η) = (0,η,f η) := by simp [state,surface]
  have hc : xy (0,η) = (0,η) := by simp [xy,hs,Y]
  simpa only [hc,hs] using h

theorem image_eq :
    ∀ᶠ p in 𝓝 (0:Plane), residual false solution (xy p) = 0 := by
  filter_upwards [solution_left.eventually_nhds,
    xy_tangent.tends.eventually solution_analytic.eventually_analyticAt] with p h ha
  have ht : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun t => solution (xy (t,p.2))) =ᶠ[𝓝 p.1] fun t => (state (t,p.2)).2.2 :=
    ht.eventually h
  have hd : HasDerivAt (fun t => state (t,p.2)) (-fields false (state p)) p.1 :=
    surface_deriv _ _
  have hx : HasDerivAt (fun t => (xy (t,p.2)).1) (-(fields false (state p)).1) p.1 :=
    px.hasFDerivAt.comp_hasDerivAt _ hd
  have hy : HasDerivAt (fun t => (xy (t,p.2)).2) (-G false (state p)) p.1 := by
    have h₁ := Y_deriv hd
    rw [Prod.snd_neg,Prod.fst_neg,Prod.fst_neg,mul_neg,← neg_add] at h₁
    exact h₁
  have hz : HasDerivAt (fun t => (state (t,p.2)).2.2) (-Z false (state p)) p.1 :=
    pz.hasFDerivAt.comp_hasDerivAt _ hd
  have hr := joint_deriv (A := solution) ha hx hy
  have hq : -(fields false (state p)).1*dx solution (xy p)+ -G false (state p)*de solution (xy p)
      = -Z false (state p) := hr.unique (hz.congr_of_eventuallyEq he)
  unfold residual
  rw [h.self_of_nhds,point_image]
  linarith only [hq]

theorem invariant : ∀ᶠ p in 𝓝 (0:Plane), residual false solution p = 0 := by
  filter_upwards [xy_tangent.inverse_tangent.tends.eventually image_eq,xy_tangent.right]
    with p h hp
  rwa [hp] at h

theorem equation : ∀ᶠ p in 𝓝 (0:Plane), dx solution p =
    de solution p*G false (point p (solution p)) - Z false (point p (solution p)) +
    87*solution p*dx solution p := by
  filter_upwards [invariant] with p hp
  have hx : (fields false (point p (solution p))).1 = -1+87*solution p := rfl
  simp only [residual,hx] at hp
  linarith only [hp]

end Switching.Two.Affine.Graph
