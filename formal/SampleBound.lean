module
public import MCSSStatementBase

public import DyadicSeries
public import SamplePath
public import SwitchGeometry

@[expose] public section

/-! A global bound in the physical clock for the affine example.
It ensures actual finite suprema at the specific sample times as well
as for short times in the asymptotic theorems. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

open Two Two.Affine Physical
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}
variable {l₀ : List (ι × ℝ)} {N : ℕ}

theorem exp_le (A : Mat) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (exp_series_hasSum_exp' (𝕂 := ℝ) A).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖)
  intro n
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

theorem generator_bound (hu : PC u) : ‖gen u‖ ≤ 88 := by
  obtain ⟨h₁,h₂⟩ := wt_mem hu
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₂),
    abs_of_nonneg h₁]
  exact (add_le_add (mul_le_mul_of_nonneg_left Dyadic.norms.1 (sub_nonneg.mpr h₂))
    (mul_le_mul_of_nonneg_left Dyadic.norms.2 h₁)).trans_eq (by ring)

theorem smooth (u : ℝ) : ContDiff ℝ 1 (act fields u) := by
  have h (j : Bool) : ContDiff ℝ 1 (fields j) :=
    contDiff_iff_contDiffAt.mpr fun p => (Affine.analytic j p).contDiffAt
  exact ((h false).const_smul (1-wt u)).add ((h true).const_smul (wt u))

theorem leg_eq (hh : 0 < h) : Physical.Segment (act fields u) h p q ↔
    homogeneous 1 q = E (gen u) h *ᵥ homogeneous 1 p := by
  have h₀ := (gen_action u).segment (v := homogeneous 1 p) rfl hh
  have h₁ : (E (gen u) h *ᵥ homogeneous 1 p) 0 = 1 := (gen_action u).leading _ _
  constructor
  · intro hq
    rw [hq.unique (smooth u) h₀]
    exact (full h₁).symm
  intro he
  have hq : q = state (E (gen u) h *ᵥ homogeneous 1 p) := congrArg state he
  rw [hq]
  exact h₀

theorem leg_bound (hu : PC u) (g : Physical.Segment (act fields u) h p q) :
    ‖homogeneous 1 q‖ ≤ Real.exp (88*h) * ‖homogeneous 1 p‖ := by
  rw [(leg_eq g.1).mp g]
  apply (Matrix.linfty_opNorm_mulVec _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (exp_le _).trans
  rw [Real.exp_le_exp,norm_smul,Real.norm_eq_abs,abs_of_pos g.1,mul_comm (88:ℝ)]
  exact mul_le_mul_of_nonneg_left (generator_bound hu) g.1.le

theorem path_bound (D : Coding W fields i.allows) (g : Physical.Path W l₀ p q) :
    ‖homogeneous 1 q‖ ≤ Real.exp (88*Physical.duration l₀) * ‖homogeneous 1 p‖ := by
  induction l₀ generalizing p with
  | nil =>
    change p = q at g
    simp [Physical.duration,g]
  | cons e l ih =>
    obtain ⟨j,t⟩ := e
    obtain ⟨p',hs,hl⟩ := g
    rw [D.action] at hs
    rw [Physical.duration,mul_add,add_comm,Real.exp_add,mul_assoc]
    exact (ih hl).trans (mul_le_mul_of_nonneg_left
      (leg_bound (i.pc (D.allowed j)) hs) (Real.exp_pos _).le)


theorem initial_bound : ‖initial‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg one_pos.le]
  intro j
  fin_cases j <;> norm_num [initial,homogeneous]

theorem all_bound (D : Coding W fields i.allows) (g : q ∈ Physical.all W T) :
    ‖homogeneous 1 q‖ ≤ Real.exp (88*T) := by
  obtain ⟨N,l,_,_,ht,hl⟩ := mem_iUnion.mp g
  have h := (path_bound D hl).trans (mul_le_of_le_one_right (Real.exp_pos _).le initial_bound)
  exact h.trans (Real.exp_le_exp.mpr (by linarith))

theorem upper (D : Coding W fields i.allows) (T : ℝ) :
    Real.exp (88*T) ∈ upperBounds (radii (Physical.all W T)) := by
  apply radius_upper (Real.exp_pos _).le
  intro z hz hq
  have he := (norm_le_pi_norm _ 3).trans (all_bound D hq)
  change ‖z‖ ≤ _ at he
  rwa [Real.norm_eq_abs,abs_of_neg hz] at he

theorem bounded (D : Coding W fields i.allows) (T : ℝ) :
    BddAbove (radii (Physical.all W T)) ∧ inradius (Physical.all W T) ≤ Real.exp (88*T) ∧
    ∀ N, BddAbove (radii (Physical.segments W T N)) ∧
      inradius (Physical.segments W T N) ≤ inradius (Physical.all W T) := by
  have h : BddAbove (radii (Physical.all W T)) := ⟨_,upper D T⟩
  exact ⟨h,inradius_upper (upper D T),fun N => inradius_mono h (subset_iUnion _ N)⟩

theorem recorded [DecidableEq ι] (D : Coding W fields i.allows) (T : ℝ) (N : ℕ) :
    Physical.reach W T N = Physical.segments W T N := by
  apply Physical.reach_eq
  intro j
  rw [D.action]
  exact (smooth _).continuous

end Switching.Certificate.Sample
