module
public import MCSSStatementBase

public import PaperPatch

@[expose] public section

/-! The integrating factor identity and its differentiated version,
as used in the coarse and sharp local estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
open MeasureTheory
variable {b h s t x e y u r K L : ℝ} {X E : ℝ → ℝ} {p : Plane}


def weightedSecond (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (b s : ℝ) :=
  weight (alongCoeff g ψ X E) s*
    ((b*deriv (deriv ψ) (X s)-alongCoeff g ψ X E s*deriv ψ (X s))*
      (velocity g ψ (X s)-b)+b*deriv ψ (X s)*deriv (velocity g ψ) (X s))

namespace Active
variable (A : Active g ψ X E h b) (P : ∀ s ∈ Icc 0 h, Patch g ψ K (X s,E s))
include A P

theorem coeff_cont : ContinuousOn (alongCoeff g ψ X E) (Icc 0 h) :=
  fun s hs => (P s hs).coeff.continuousAt.comp_continuousWithinAt (f := fun t => (X t,E t))
    ((A.xcont.prodMk A.econt) s hs)

theorem integrating (hs : s ∈ Ioo 0 h) :
    HasDerivAt (weightedError g ψ X E) (weightedRate g ψ X E b s) s := by
  have hp := P s (Ioo_subset_Icc_self hs)
  have hd := (weight_deriv (A.coeff_cont P) hs).mul (A.error s hs)
  have he : g (X s) (ψ (X s)+E s) =
      velocity g ψ (X s)*deriv ψ (X s)+alongCoeff g ψ X E s*E s := by
    rw [← hp.match_speed]
    exact sub_eq_iff_eq_add'.mp hp.eq
  rw [he] at hd
  unfold weightedRate
  convert hd using 1
  · rfl
  ring

theorem second (hs : s ∈ Ioo 0 h) :
    HasDerivAt (weightedRate g ψ X E b) (weightedSecond g ψ X E b s) s := by
  have hp := P s (Ioo_subset_Icc_self hs)
  have hu := hp.curve.deriv.differentiableAt.hasDerivAt.comp s (A.ray s hs)
  have hv := hp.speed.differentiableAt.hasDerivAt.comp s (A.ray s hs)
  have hd := ((weight_deriv (A.coeff_cont P) hs).mul hu).mul (hv.sub_const b)
  unfold weightedSecond
  convert hd using 1
  · rfl
  simp only [Function.comp_apply,Pi.mul_apply]
  ring

omit A in
theorem integrating_bound (hk : 0 < K) (hh : h ≤ 1/K) (hs : s ∈ Icc 0 h) :
    |weight (alongCoeff g ψ X E) s-1| ≤ 2*K*h := by
  apply le_trans (weight_bound hk hs hh (fun t ht => (P t ht).bound))
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
end Active


def Integrating (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (h b K : ℝ) : Prop :=
  Active g ψ X E h b ∧
  (∀ s ∈ Icc 0 h, 0 < weight (alongCoeff g ψ X E) s ∧
    |weight (alongCoeff g ψ X E) s-1| ≤ 2*K*h) ∧
  (∀ s ∈ Ioo 0 h,
    HasDerivAt (fun s => ψ (X s)+E s) (g (X s) (ψ (X s)+E s)) s ∧
    HasDerivAt (weightedError g ψ X E) (weightedRate g ψ X E b s) s ∧
    HasDerivAt (weightedRate g ψ X E b) (weightedSecond g ψ X E b s) s)

def IntegrationLaw (G : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ {a a' u} (v : Leg G u a a'), 0 < wt u →
    v.On (fun q => ‖q‖ ≤ r) → wt u*v.h ≤ 1/K →
    Integrating g ψ (legX v) (legE v) (wt u*v.h) (activeSlope u) K

theorem Normal.integration_law (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) (H₁ : Horizontal G g ψ) :
    IntegrationLaw G g ψ := by
  obtain ⟨r,hr,h⟩ := H₁.active
  obtain ⟨K,R,hk,hR,hh⟩ := N.patch D
  refine ⟨min r R,K,by positivity,hk,?_⟩
  intro a a' u v hp hv ht
  have ha := h v hp (fun _ hs => (hv _ hs).trans (min_le_left _ _))
  have hs (s : ℝ) (hs : s ∈ Icc 0 (wt u*v.h)) :
      Patch g ψ K (legX v s,legE v s) := by
    have h₀ : s/wt u ∈ Icc 0 v.h :=
      ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (hs.2.trans_eq (mul_comm _ _))⟩
    have h₁ := box.mp ((hv _ h₀).trans (min_le_right _ _))
    exact hh _ (norm_prod_le_iff.mpr ⟨h₁.1,h₁.2.1⟩)
  exact ⟨ha,fun s h₁ => ⟨weight_pos _ _,Active.integrating_bound hs hk ht h₁⟩,
    fun s h₁ => ⟨ha.scalar_equation h₁ (hs s (Ioo_subset_Icc_self h₁)).curve.differentiableAt,
      ha.integrating hs h₁,ha.second hs h₁⟩⟩

theorem Normal.integration (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    IntegrationLaw (shadow (centered M ψ)) g ψ ∧ IntegrationLaw (scalar (centered M ψ)) g ψ :=
  ⟨N.integration_law D (N.horizontal_legs D).1,N.integration_law D (N.horizontal_legs D).2⟩

end Switching.Two.Paper
