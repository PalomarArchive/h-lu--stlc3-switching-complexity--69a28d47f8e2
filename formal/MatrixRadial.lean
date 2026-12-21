module
public import MCSSStatementBase

public import MatrixStationary

@[expose] public section

/-! Differentiating a one-variable analytic remainder loses only
one power. The two contributions to the radial derivative are kept
separate before estimating them along the optimizing curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

variable {n : ℕ}

theorem Expansion.analytic (h : Expansion 0 id n u v) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ u 0 := by
  obtain ⟨w,hw,he⟩ := h
  exact (hv.add (((analyticAt_id (𝕜 := ℝ)).pow n).mul hw)).congr
    (show u =ᶠ[𝓝 (0:ℝ)] fun x => v x+x^n*w x from he).symm

theorem Expansion.differentiate (h : Expansion 0 id (n+1) u v) (hv : AnalyticAt ℝ v 0) :
    Expansion 0 id n (deriv u) (deriv v) := by
  obtain ⟨w,hw,he⟩ := h
  have hh : u =ᶠ[𝓝 (0:ℝ)] (fun x => v x+x^(n+1)*w x) := he
  refine ⟨fun x => ((n:ℝ)+1)*w x+x*deriv w x,
    (analyticAt_const.mul hw).add (analyticAt_id.mul hw.deriv),?_⟩
  filter_upwards [hv.eventually_analyticAt,hw.eventually_analyticAt,hh.deriv] with x hx hz hy
  have hd := hx.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' x).pow (n+1)).mul hz.differentiableAt.hasDerivAt)
  rw [hy]
  change deriv (v + (fun t : ℝ => t) ^ (n+1)*w) x = _
  rw [hd.deriv]
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply,id_eq]
  ring

theorem curve_deriv (r : ℝ) :
    HasDerivAt curve (r*(3+57*r+4*best*r^2)) r := by
  have h := hasDerivAt_id' r
  unfold curve theta
  convert (((h.pow 2).const_mul (3/2)).add ((h.pow 3).const_mul 19)).add
    ((h.pow 4).const_mul best) using 1
  norm_num
  ring

theorem height_along :
    ∀ᶠ r in 𝓝 (0:ℝ), deriv Hcurve r = dx height (along r) +
      r*(3+57*r+4*best*r^2)*de height (along r) := by
  have ht : Tendsto along (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (analytic_along 0).continuousAt.tendsto
  filter_upwards [ht.eventually analytic_height.eventually_analyticAt] with r h
  have hh := joint_deriv (u := fun x => x) (v := curve) h (hasDerivAt_id' r) (curve_deriv r)
  rw [one_mul] at hh
  exact hh.deriv

theorem partial_r :
    Expansion 0 id 6 (fun t => dx height (along t)) (fun _ => 0) := by
  have hd := Expansion.differentiate (n := 8) level_value (by fun_prop)
  obtain ⟨w,hw,he⟩ := hd
  obtain ⟨s,hs,hη⟩ := partial_eta
  refine ⟨fun x => -8*gain*x+x^2*w x-(3+57*x+4*best*x^2)*s x,by fun_prop,?_⟩
  filter_upwards [height_along,he,hη] with x hd' hh hx
  have h₀ : deriv (fun x : ℝ => -gain*x^8) x = -gain*(8*x^7) := by
    simp
  rw [hd',h₀,hx] at hh
  simp only [id_eq] at hh ⊢
  linear_combination hh

theorem derivatives :
    (fun t => deriv (H₀ t) (curve t)) =O[𝓝 (0:ℝ)] (fun t => t^5) ∧
    (fun t => deriv (fun x => H₀ x (curve t)) t) =O[𝓝 (0:ℝ)] (fun t => t^6) := by
  have ht : Tendsto along (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (analytic_along 0).continuousAt.tendsto
  have hh := ht.eventually analytic_height.eventually_analyticAt
  have he : (fun t => deriv (H₀ t) (curve t)) =ᶠ[𝓝 (0:ℝ)] (fun t => de height (along t)) :=
    hh.mono fun t h => (de_deriv (r := t) (η := curve t) h).deriv
  have hr : (fun t => deriv (fun x => H₀ x (curve t)) t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => dx height (along t)) :=
    hh.mono fun t h => (dx_deriv (r := t) (η := curve t) h).deriv
  have h₁ := (partial_eta.congr he.symm (.of_forall fun _ => rfl)).bigO
  have h₂ := (partial_r.congr hr.symm (.of_forall fun _ => rfl)).bigO
  simpa only [sub_zero,id_eq] using And.intro h₁ h₂

end Switching.Two.Affine.Flow
