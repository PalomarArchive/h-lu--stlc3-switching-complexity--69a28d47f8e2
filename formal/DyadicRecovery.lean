module
public import MCSSStatementBase

public import DyadicMargin

@[expose] public section

/-! Combining the prefix and the closing certificate. The constants
below are explicit reciprocal bounds on the error and the target radius.
The word, cube, and preconditioner are fixed before the target is chosen. -/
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

noncomputable def fees (W : List (ℝ × ℝ)) (C : Cube) (u : Vec) (i : Fin 3) :=
  |Certificate.row i ((asOp C.R) (endpoint (start W) C.point))| / val C.r +
    bound (C.U u) i

theorem Pass.prices (h : Pass C v d K L N D) (g : Block i₀ l Vec.zero v d n) (i : Fin 3) :
    fees (decode l) C v i < 1/(K:ℝ) :=
  Cube.correction h.safe (reciprocal h.factor).1 h.cheap g.end_state.1 g.end_state.2 i

theorem Pass.real_test (h : Pass C v d K L N D) (g : Block i₀ l Vec.zero v d n) :
    Test (decode l) C.point (val C.r) C.R (C.U v) ∧
    1/(L:ℝ) < size (decode l) C.point (val C.r) C.R (C.U v) := by
  obtain ⟨hr,hh,_⟩ := Cube.details h.safe
  have hp i := (h.prices g i).trans_le (reciprocal h.factor).2
  refine ⟨⟨hr,hh,?_,fun _ ht => Cube.jac h.safe g.end_state.1 g.end_state.2 ht,?_⟩,
    margin hr (by exact_mod_cast h.positiveL) (mass_bound C h.bound) hp⟩
  · rw [g.time_eq]
    exact h.time_limit.1
  intro i
  have h₁ := hp i
  rw [fees,asOp_apply] at h₁
  exact h₁.trans (by norm_num)

structure Returns (V : ι → State → State) (W : List (ℝ × ℝ)) (C : Cube) (u : Vec)
    (n K L N D : ℕ) : Prop where
  test : Test W C.point (val C.r) C.R (C.U u)
  rate : ∀ i, fees W C u i < 1/(K:ℝ)
  prices : 2 ≤ K ∧ 0 < L ∧ 0 < D
  triples : ∃ (w : List (ι × ℝ)) (j k : ι), Physical.Path V w 0 (state (start W)) ∧
    w.length ≤ n+1 ∧ Physical.duration w = time W ∧
    V j = Affine.fields true ∧ V k = Affine.fields false ∧
    ∀ z : State, ‖z‖ ≤ 1/(L:ℝ) →
      ∃ t ∈ ball C.point (val C.r), Sample.positive t ∧ endpoint (start W) t = z ∧
        Function.Bijective (fderiv ℝ (endpoint (start W)) t) ∧
        Physical.Path V (w ++ Sample.final j k t) 0 z ∧
        (w ++ Sample.final j k t).length ≤ n+3+1 ∧
        Physical.duration (w ++ Sample.final j k t) < N/(D:ℝ) ∧
        Physical.duration (w ++ Sample.final j k t) < 2*time W

theorem Pass.returns (B : Physical.Coding V Affine.fields i₀.allows)
    (h : Pass C v d K L N D) (g : Block i₀ l Vec.zero v d (n+1)) :
    Returns V (decode l) C v n K L N D := by
  obtain ⟨h₀,h₁⟩ := h.real_test g
  obtain ⟨_,w,j,k,hw,hn,ht,hj,hk,hq⟩ := h₀.physical B g.allowed
  have h₂ := g.allowed.reduced.2.1.trans_eq g.count
  refine ⟨h₀,h.prices g,⟨h.factor,h.positiveL,h.positiveD⟩,w,j,k,hw,hn.trans_le h₂,ht,hj,hk,?_⟩
  intro z hz
  obtain ⟨t,ha,hb,hc,hd,he,hf,hg⟩ := hq z (hz.trans h₁.le)
  refine ⟨t,ha,hb,hc,hd,he,by omega,?_,hg⟩
  rw [(length_time w j k t).2,ht,g.time_eq]
  exact (add_le_add_right (cube (ball_subset_closedBall ha) h₀.positive_box).2 _).trans_lt
    h.time_limit.2

theorem Returns.covered (h : Returns V W C u n K L N D) :
    0 < 1/(L:ℝ) ∧ closedBall 0 (1/(L:ℝ)) ⊆ Physical.segments V (N/(D:ℝ)) (n+3) := by
  refine ⟨one_div_pos.mpr (by exact_mod_cast h.prices.2.1),?_⟩
  intro z hz
  obtain ⟨w,j,k,_,_,_,_,_,hq⟩ := h.triples
  rw [mem_closedBall,dist_zero_right] at hz
  obtain ⟨t,_,_,_,_,hp,hn,ht,_⟩ := hq z hz
  exact ⟨_,by simp [Sample.final],hn,ht,hp⟩

end Switching.Certificate.Dyadic
