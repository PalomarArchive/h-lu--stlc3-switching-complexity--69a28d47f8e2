module
public import MCSSStatementBase

public import SampleCompleteness
public import PaperTheorems

@[expose] public section

/-! The matrix formulation of the two principal counterexamples.
The equivalence of the supremum with coverage of the open ball here
holds at every positive budget time, using the global affine bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator
open Two Two.Affine Physical

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ}
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}
variable {l₀ : List (ι × ℝ)} {N : ℕ}

def available (i : Kind) (T : ℝ) (N : ℕ) (q : State) : Prop :=
  ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ time w < T ∧
    Legal i w ∧ state (start w) = q

variable [DecidableEq ι]

structure Global (W : ι → State → State) [DecidableEq ι] (i : Kind) : Prop where
  path : ∀ T N q, q ∈ Physical.reach W T N ↔ available i T N q
  growth : ∀ T N, Physical.radius W T N ≤ Physical.fullRadius W T ∧
    Physical.fullRadius W T ≤ Real.exp (88*T)
  criterion : ∀ T, 0 < T → ∀ N, 0 < Physical.radius W T N ↔ Physical.minimum W T ≤ N
  ball : ∀ T N r, 0 ≤ r →
    ((∀ q ∈ euclidean r, available i T N q) ↔ r ≤ Physical.radius W T N)
  unlimited : ∀ T, 0 < T → 0 < Physical.fullRadius W T ∧
    (∀ r, 0 ≤ r → ((∀ q ∈ euclidean r, ∃ N, available i T N q) ↔
      r ≤ Physical.fullRadius W T))
  finite : ∀ T, 0 < T → ∃ N r, 0 < r ∧ ∀ q ∈ euclidean r, available i T N q
  negative : ∀ N, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
    ∀ z : ℝ, z < 0 → ¬available i T N (0,0,z)

theorem global_coverage (D : Coding W fields i.allows) (h : Genuine W) : Global W i := by
  have h₀ (T : ℝ) (N : ℕ) : BddAbove (radii (Physical.reach W T N)) := by
    rw [h.count]
    exact ((bounded D T).2.2 N).1
  have he (T : ℝ) (N : ℕ) (q : State) : q ∈ Physical.reach W T N ↔ available i T N q :=
    reachable_iff D
  have he' (T : ℝ) (q : State) : q ∈ Physical.all W T ↔ ∃ N, available i T N q := by
    simp only [Physical.all,mem_iUnion,← h.count,he]
  refine ⟨he,?_,?_,?_,?_,?_,?_⟩
  · intro T N
    rw [Physical.radius,h.count]
    exact ⟨((bounded D T).2.2 N).2,(bounded D T).2.1⟩
  · intro T hT N
    exact (inradius_pos (h₀ T N)).trans (Physical.budget_iff h hT N)
  · intro T N r hr
    simp only [← he]
    exact radius_iff (h₀ T N) hr
  · intro T hT
    refine ⟨(inradius_pos (bounded D T).1).mpr (h.stlc T hT),?_⟩
    intro r hr
    simp only [← he']
    exact radius_iff (bounded D T).1 hr
  · intro T hT
    obtain ⟨N,r,hr,hb⟩ := h.ball T hT
    exact ⟨N,r,hr,fun q hq => (he T N q).mp ((h.count T N).symm ▸ hb hq)⟩
  intro N
  simpa only [he] using h.missed N

theorem both : Global fields .ends ∧ Global (blend fields) .interval :=
  ⟨global_coverage (discrete fields) Paper.affine_law.1.system,
    global_coverage (interval fields) Paper.affine_law.2.system⟩

end Switching.Certificate.Sample
