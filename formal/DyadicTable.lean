module
public import MCSSStatementBase

public import DyadicReadout

@[expose] public section

/-! The columns of the affine sample table. Positive sign refers to
depth (negative height). Counts are for the prefix, before closing. -/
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
variable {N D K L : ℕ}
variable {ι : Type} {V : ι → State → State}
variable {a₀ b₀ m₀ q₀ : ℕ} {s₀ y₀ : ℝ} {A₁ : Box}

structure Display where
  positiveDepth : Bool
  timeUnits : ℕ
  timeDen : ℕ
  relative : ℕ
  depth : ℕ
  predict : ℕ
  residualUnits : ℕ
  residualDen : ℕ

def confirms (i : Kind) (u : Vec) (d n : ℕ) (r : Display) : Bool :=
  decide (0 < d ∧ 0 < top i n d ∧ larger r.positiveDepth (top i n d) (bottom i)) &&
  heightSign r.positiveDepth u.z &&
  roundedCheck d d scale r.timeUnits r.timeDen 1 &&
  roundedCheck (top i n d) (top i n d) (bottom i) r.relative 1000000 i.power &&
  roundedCheck (delta (top i n d) (bottom i)) (delta (top i n d) (bottom i))
    (top i n d) r.predict 1000000 1 &&
  depthTest u d r.depth && residualTest u d r.residualUnits r.residualDen

structure Accurate (i : Kind) (l : Data) (n : ℕ) (r : Display) : Prop where
  legal : Legal i (decode l)
  count : (decode l).length = n+1
  positive : 0 < time (decode l)
  time_eq : Near (time (decode l)) r.timeUnits r.timeDen
  budget : Near (index i n (time (decode l))) r.relative 1000000
  sign : 0 < orient r.positiveDepth (-(start (decode l)) 3)
  depth : Near (orient r.positiveDepth (signedDepth (start (decode l)) (time (decode l))))
    r.depth 1000000
  model : Near (orient r.positiveDepth (prediction i n (time (decode l)))) r.predict 1000000
  xy : Near (residual (start (decode l)) (time (decode l))) r.residualUnits r.residualDen
  small : residual (start (decode l)) (time (decode l)) < 1/10^10

theorem report {r₀ : Display} (g : Block i₀ l Vec.zero v d (n+1))
    (h : confirms i₀ v d n r₀ = true) : Accurate i₀ l n r₀ := by
  simp only [confirms,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hp,hl⟩,hs⟩,ht⟩,hi⟩,hm⟩,hz⟩,hr⟩ := h
  obtain ⟨h₁,_,h₂⟩ := depth_ok g.end_state.2 hd hs hz
  obtain ⟨h₃,h₄⟩ := residual_ok g.end_state.2 hd hr
  refine ⟨g.allowed,g.count,g.time_eq ▸ val_pos hd,?_,?_,h₁,?_,?_,?_,?_⟩
  · rw [g.time_eq]
    exact (val_range d).readout (val_nonneg d) ht
  · rw [g.time_eq]
    exact index_bound hi
  · rw [g.time_eq]
    exact h₂
  · rw [g.time_eq]
    exact (predicted hp hl hm).2
  · rw [g.time_eq]
    exact h₃
  · rw [g.time_eq]
    exact h₄

end Switching.Certificate.Dyadic
