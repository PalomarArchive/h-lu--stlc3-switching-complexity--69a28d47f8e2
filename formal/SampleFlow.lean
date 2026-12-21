module
public import MCSSStatementBase

public import AffineMatrix
public import PhysicalModes

@[expose] public section

/-! Exact matrix exponentials for physical arcs of (1.1). The first
coordinate stays equal to one along each homogeneous trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

def pick (i : Fin 4) : Col →L[ℝ] ℝ := ContinuousLinearMap.proj i
def state : Col →L[ℝ] State := (pick 1).prod ((pick 2).prod (pick 3))

def right (v : Col) : Mat →L[ℝ] Col :=
  ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap

@[simp] theorem right_apply (v : Col) (B : Mat) : right v B = B *ᵥ v := rfl

def evolves (B : Mat) (V : State → State) : Prop :=
  ∀ q, B *ᵥ homogeneous 1 q = homogeneous 0 (V q)

def E (B : Mat) (s : ℝ) := exp (s • B)

@[simp] theorem E_zero (B : Mat) : E B 0 = 1 := by simp [E]

theorem dE (B : Mat) (s : ℝ) : HasDerivAt (E B) (B * E B s) s :=
  hasDerivAt_exp_smul_const' B s

theorem analytic (B : Mat) (s : ℝ) : AnalyticAt ℝ (E B) s :=
  (NormedSpace.exp_analytic _).comp ((analyticAt_id (𝕜 := ℝ)).smul analyticAt_const)

theorem column_derivative (B : Mat) (v : Col) (s : ℝ) :
    HasDerivAt (fun t => E B t *ᵥ v) (B *ᵥ E B s *ᵥ v) s := by
  rw [mulVec_mulVec,← right_apply v (B * E B s)]
  have hd := (right v).hasFDerivAt.comp_hasDerivAt s (dE B s)
  simpa only [Function.comp_def,right_apply] using! hd

theorem column (v : Col) : v = homogeneous 1 (state v)+(v 0-1) • homogeneous 1 0 := by
  funext i
  fin_cases i
  · change v 0 = 1+(v 0-1)*1
    ring
  · change v 1 = v 1+(v 0-1)*0
    ring
  · change v 2 = v 2+(v 0-1)*0
    ring
  · change v 3 = v 3+(v 0-1)*0
    ring

theorem evolves.first (g : evolves B V) (v : Col) : (B *ᵥ v) 0 = 0 := by
  rw [column v,mulVec_add,mulVec_smul,g _,g _]
  change 0+(v 0-1)*0 = 0
  ring

theorem evolves.leading (g : evolves B V) (v : Col) (s : ℝ) : (E B s *ᵥ v) 0 = v 0 := by
  have hd (u : ℝ) : HasDerivAt (fun t => (E B t *ᵥ v) 0) 0 u := by
    rw [← g.first (E B u *ᵥ v)]
    exact (pick 0).hasFDerivAt.comp_hasDerivAt u (column_derivative B v u)
  simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0

theorem full (hv : v 0 = 1) : v = homogeneous 1 (state v) := by
  simpa [hv] using column v

theorem evolves.segment (g : evolves B V) (hv : v 0 = 1) (hh : 0 < h) :
    Physical.Segment V h (state v) (state (E B h *ᵥ v)) := by
  refine ⟨hh,fun u => state (E B u *ᵥ v),by simp,rfl,?_⟩
  intro u _
  have hd := state.hasFDerivAt.comp_hasDerivAt u (column_derivative B v u)
  have he : B *ᵥ E B u *ᵥ v =
      homogeneous 0 (V (state (E B u *ᵥ v))) :=
    (congrArg (B *ᵥ ·) (full ((g.leading v u).trans hv))).trans (g _)
  rw [he] at hd
  exact hd.hasDerivWithinAt

end Switching.Certificate.Sample
