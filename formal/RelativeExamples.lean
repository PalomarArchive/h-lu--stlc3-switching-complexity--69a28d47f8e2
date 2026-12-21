module
public import MCSSStatementBase

public import RelativeModel

@[expose] public section

/-! The relative hypotheses are consequences of the actual polynomial
identities and the smooth reciprocal in the affine clock. -/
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

namespace Affine
set_option maxHeartbeats 15000000 in
theorem relative : Relative model 4 (3/2) (369589791/1120) := by
  obtain ⟨K,hk,hm⟩ := wm_small
  apply Relative.four (den := den) (m := wm) (p := wp)
    (A := lift0) (B := lift1) (E := lift2) hk _ den0 hm _ _ _ (by rw [jet.1]; ring) jet.2
    sum_exact graph_rates
  · exact (contDiff_const.sub (contDiff_const.mul coord.cp)).contDiffAt
  · unfold lift0; fun_prop
  · unfold lift1; fun_prop
  · unfold Function.uncurry lift2; fun_prop
end Affine

namespace Quadratic
theorem relative : Relative model 4 1 (7/16) := by
  apply Relative.four (K := 0) (m := fun _ _ => 0) (p := wp) (den := fun _ _ => 1)
    (A := lift0) (B := lift1) (E := lift2) le_rfl contDiffAt_const rfl
    (Eventually.of_forall (fun q => by simp)) _ _ _ _ _ _ graph_rates
  · unfold lift0; fun_prop
  · unfold lift1; fun_prop
  · unfold Function.uncurry lift2; fun_prop
  · norm_num [lift0]
  · norm_num [lift2]
  · intro x e; exact add_zero _
end Quadratic

namespace Family
theorem relative (k : ℕ) : Relative (model k) k 1 1 := by
  refine ⟨1,le_rfl,?_⟩
  filter_upwards with q u hu
  rw [exact_vertical,predicted,errSq,highMoment,one_mul,one_mul,sub_self,abs_zero,one_mul]
  exact mul_nonneg (norm_nonneg q) (raw_nonneg k hu _)

theorem integral_height (k : ℕ) (w : Trip (model k) C a b) :
    b.2.2-a.2.2 = w.energy-w.amplitude k := by
  have hf (u : ℝ) : Continuous (fun q : State => wt u*(errSq q-highMoment k q)) :=
    continuous_const.mul (cont_err.sub (cont_high k))
  have h₁ := along_w.above w hf (w.everywhere (fun q u _ => (exact_vertical k q u).le))
  have h₂ := along_w.below w hf (w.everywhere (fun q u _ => (exact_vertical k q u).ge))
  have h : b.2.2-a.2.2 = w.active (fun q => errSq q-highMoment k q) := le_antisymm h₁ h₂
  rw [h,w.active_sub cont_err (cont_high k)]
  rfl
end Family

end Switching.Two
