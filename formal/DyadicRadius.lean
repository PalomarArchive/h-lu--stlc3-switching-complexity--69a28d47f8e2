module
public import MCSSStatementBase

public import DyadicRecovery
public import SampleBound
public import PhysicalRadius

@[expose] public section

/-! Explicit certified Euclidean inradii in the notation of Theorem 1.2.
The proof for a particular sample never uses the asymptotic theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}
variable {A₀ B₀ F₀ : Box}
variable {u v : Vec}
open Sample Two
variable {d f m : ℕ} {l l' : Data} {w : Vec} {i₀ : Kind}
variable {r s : ℝ} {z t : State} {J : Fin 3 → Vec}
variable {W : List (ℝ × ℝ)} {R : Rows} {j₀ : Fin 3}
variable {C : Cube} {N D K L : ℕ}
variable {ι : Type} {V : ι → State → State}

open Physical
variable [DecidableEq ι] {T : ℝ}

structure Quantified (V : ι → State → State) [DecidableEq ι] (T : ℝ) (N : ℕ) (r : ℝ) : Prop where
  positive : 0 < r
  ball : euclidean r ⊆ Physical.reach V T N
  segments : closedBall 0 r ⊆ Physical.segments V T N
  interior : (0:State) ∈ interior (Physical.reach V T N)
  budget : Physical.minimum V T ≤ N
  radius : r ≤ Physical.radius V T N
  full : Physical.radius V T N ≤ fullRadius V T
  finite : fullRadius V T ≤ Real.exp (88*T)

theorem quantify (B : Coding V Affine.fields i₀.allows)
    (h : 0 < r ∧ closedBall 0 r ⊆ Physical.segments V T N) :
    Quantified V T N r := by
  obtain ⟨_,h₀,h₁⟩ := bounded B T
  have hb : euclidean r ⊆ Physical.reach V T N := by
    rw [recorded B]
    exact fun _ hq => h.2 (mem_closedBall_zero_iff.mpr (euclidean_box h.1 hq))
  have hi := ball_interior h.1 hb
  refine ⟨h.1,hb,h.2,hi,Nat.sInf_le hi,inradius_ge ?_ h.1 hb,?_,h₀⟩
  · rw [recorded B]
    exact (h₁ N).1
  rw [Physical.radius,recorded B]
  exact (h₁ N).2

omit [DecidableEq ι] in
theorem Returns.regular (h : Returns V W C u n K L N D) :
    ∃ t ∈ ball C.point (val C.r), Sample.positive t ∧
    endpoint (start W) t = 0 ∧ Function.Bijective (fderiv ℝ (endpoint (start W)) t) ∧
    ∀ x ∈ closedBall C.point (val C.r), endpoint (start W) x = 0 → x = t := by
  obtain ⟨t,ht,hp,_,he,hd,hu⟩ := h.test.regular_return
  exact ⟨t,ht,hp,he,hd,hu⟩

end Switching.Certificate.Dyadic
