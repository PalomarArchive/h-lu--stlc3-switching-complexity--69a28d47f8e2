import OriginalSequence

/-! Both original alphabets and both conclusions of Section 4, for the
physical input schedules before or after suppression of redundant cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric Physical Paper
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ} {i : Kind}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {ι : Type} {V : ι → State → State}

def FromPhysical (F G : Pair) (k : ℕ) (c ν ν₁ β : ℝ) : Prop :=
  Reads (i := .ends) (discrete F) G k ∧
  Reads (i := .interval) (interval F) G k ∧
  AnyCuts G k c ν ν₁ β

theorem from_physical (hF : ∀ j x, AnalyticAt ℝ (F j) x)
    (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (hp : AnyCuts (centered M ψ) k c ν ν₁ β) :
    FromPhysical F (centered M ψ) k c ν ν₁ β := by
  have hv : ∀ j, Continuous (F j) :=
    fun j => continuous_iff_continuousAt.mpr fun x => (hF j x).continuousAt
  have hw : ∀ j, Continuous (blend F j) :=
    fun j => continuous_iff_continuousAt.mpr fun x => (blend_analytic hF j x).continuousAt
  exact ⟨read_tail (i := .ends) (discrete F) (discrete_injective F) hv (hF · _) N D,
    read_tail (i := .interval) (interval F) (interval_injective F) hw (hF · _) N D,hp⟩

theorem affine :
    FromPhysical Affine.fields (centered Affine.Flow.modes Affine.Flow.ψ)
      4 (3/2) (2/3) (-17/3) (3/2) :=
  from_physical Affine.analytic affine_normal affine_data affine_cuts

theorem quadratic :
    FromPhysical Quadratic.fields (centered Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1 :=
  from_physical Quadratic.analytic quadratic_normal quadratic_data quadratic_cuts

theorem family (k : ℕ) (hk : 4 ≤ k) :
    FromPhysical (Family.fields k) (centered (Family.fields k) Poly.ψ) k 1 (1/2) (1/2) 1 :=
  from_physical (Family.analytic k) (family_normal k) (family_data k hk) (family_cuts k hk)

end Switching.Two.Reduction
