module

public import AuxSeed.MatrixClock

@[expose] public section

/-! Parametrize the stationary curve by the original x coordinate.
The inverse parameter and the clock have analytic, two-sided errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

variable {n : ℕ}

theorem quotient (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    ∃ w : ℝ → ℝ, AnalyticAt ℝ w 0 ∧ ∀ t, u t = t*w t := by
  refine ⟨dslope u 0,hu.choose_spec.dslope_fslope.analyticAt,?_⟩
  intro x
  simpa [hz] using (sub_smul_dslope u 0 x).symm

theorem Expansion.substitute {w : ℝ → ℝ} (h : Expansion 0 id n u v)
    (hw : AnalyticAt ℝ w 0) (hz : w 0 = 0) :
    Expansion 0 id n (fun t => u (w t)) (fun t => v (w t)) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨z,ha,hb⟩ := quotient hw hz
  have ht : Tendsto w (𝓝 (0:ℝ)) (𝓝 0) := by simpa [hz] using hw.continuousAt.tendsto
  have hg' : AnalyticAt ℝ g (w 0) := by rw [hz]; exact hg
  refine ⟨fun t => (z t)^n*g (w t),(ha.pow _).mul (hg'.comp hw),?_⟩
  filter_upwards [ht.eventually he] with t h
  rw [h]
  simp only [id_eq,hb t,mul_pow,mul_assoc]

def ray (r : ℝ) := parameter r 19 best
theorem ray_analytic : AnalyticAt ℝ ray 0 := by unfold ray parameter; fun_prop
theorem ray_eq (r : ℝ) : curve r = r^2*ray r := theta_eq _ _ _

theorem X_expansion : Expansion 0 id 3 X id := by
  refine (gradeX (analyticAt_id (z := (0:ℝ))) rfl ray_analytic).congr ?_ (.of_forall fun _ => rfl)
  filter_upwards with r
  unfold X surface
  rw [ray_eq]
  rfl

theorem Z_expansion : Expansion 0 id 3 Z (fun t => t^2/2) := by
  refine (gradeZ (analyticAt_id (z := (0:ℝ))) rfl ray_analytic).congr ?_ (.of_forall fun _ => rfl)
  filter_upwards with r
  unfold Z surface
  rw [ray_eq]
  rfl

theorem G_expansion : Expansion 0 id 3 Gcurve (fun t => 2*t+21*t^2) := by
  refine ((gradeG (analyticAt_id (z := (0:ℝ))) rfl ray_analytic).congr
    (p := Gcurve) ?_ (.of_forall fun _ => rfl)).chain ?_
  · filter_upwards with r
    unfold Gcurve
    rw [ray_eq]
    rfl
  refine ⟨fun t => 76+4*best*t,by fun_prop,?_⟩
  filter_upwards with t
  simp only [ray,parameter,id_eq]
  ring

theorem X_tangent : Tangent X := by
  have hd := Expansion.differentiate (n := 2) X_expansion analyticAt_id
  refine ⟨X_expansion.value rfl (by decide),X_expansion.analytic analyticAt_id,?_⟩
  have h : deriv X 0 = 1 := by simpa using hd.value rfl (by decide)
  have hx := (X_expansion.analytic analyticAt_id).differentiableAt.hasDerivAt
  rw [h] at hx
  convert hx.hasFDerivAt using 1
  ext
  simp

def χ := X_tangent.inv
def ψ (x : ℝ) := curve (χ x)

@[simp] theorem χ_zero : χ 0 = 0 := X_tangent.inv_zero
@[simp] theorem ψ_zero : ψ 0 = 0 := by simp [ψ]
theorem χ_analytic : AnalyticAt ℝ χ 0 := X_tangent.inverse_analytic
theorem ψ_analytic : AnalyticAt ℝ ψ 0 := (analytic_curve _).comp χ_analytic
theorem χ_tends : Tendsto χ (𝓝 (0:ℝ)) (𝓝 0) := X_tangent.inverse_tangent.tends

theorem χ_expansion : Expansion 0 id 3 χ id := by
  obtain ⟨g,hg,he⟩ := X_expansion.substitute χ_analytic χ_zero
  refine ⟨fun t => -g t,hg.neg,?_⟩
  have h : ∀ᶠ t in 𝓝 (0:ℝ), X (χ t) = t := X_tangent.right
  filter_upwards [he,h] with t hh ht
  rw [ht] at hh
  simp only [id_eq] at hh ⊢
  linarith

end ProofSeedSwitching.Two.Affine.Flow
