module
public import MCSSStatementBase

public import DyadicRecovery
public import DyadicDecimal

@[expose] public section

/-! Refinement for the last two columns of the six negative samples.
Only the initial enclosure is recentered. The eight half-size cubes
cover the closed duration cube, including all separating faces. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

def Box.reduce (u : Box) : Box := ⟨u.a-u.b,u.b-u.a,u.e⟩

theorem Box.Has.reduce (h : A₀.Has x) : A₀.reduce.Has x := by
  have he : A₀.reduce.center = A₀.center := by
    rw [Box.reduce,center,center]
    rcases le_total A₀.a A₀.b with h'|h'
    · rw [Nat.sub_eq_zero_of_le h',val_zero]
      simp only [val,Nat.cast_sub h',sub_div,zero_sub,neg_sub]
    rw [Nat.sub_eq_zero_of_le h',val_zero]
    simp only [val,Nat.cast_sub h',sub_div,sub_zero]
  rw [Has,he]
  exact h

def Vec.reduce (u : Vec) : Vec := ⟨u.x.reduce,u.y.reduce,u.z.reduce⟩

theorem Vec.Has.reduce (h : u.Has p) : u.reduce.Has p := ⟨h.1.reduce,h.2.1.reduce,h.2.2.reduce⟩

def slab (n m : ℕ) (b : Bool) : Box :=
  (Box.fixed (if b then n+m else n-m)).pad m

theorem half_cover (hn : m ≤ n) (hx : |x-val n| ≤ val (m+m)) :
    ∃ b : Bool, (slab n m b).Has x := by
  rw [val_add,abs_le] at hx
  rcases le_total x (val n) with h|h
  · refine ⟨false,(Box.has_fixed (n-m)).pad ?_⟩
    have he : val (n-m) = val n-val m := by simp only [val,Nat.cast_sub hn,sub_div]
    rw [he,abs_le]
    constructor <;> linarith
  refine ⟨true,(Box.has_fixed (n+m)).pad ?_⟩
  rw [val_add,abs_le]
  constructor <;> linarith

abbrev Corner := Bool × Bool × Bool

def max8 (f : Corner → ℕ) :=
  let m b i := max (f (b,i,false)) (f (b,i,true))
  let s b := max (m b false) (m b true)
  max (s false) (s true)

theorem max8_le (f : Corner → ℕ) (b : Corner) : f b ≤ max8 f := by
  rcases b with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> unfold max8 <;>
    simp only [le_sup_iff] <;> tauto

def Cube.sectionBox (C : Cube) (b : Corner) : Vec :=
  ⟨slab (C.times 0) (C.r/2) b.1,slab (C.times 1) (C.r/2) b.2.1,slab (C.times 2) (C.r/2) b.2.2⟩

theorem Cube.cover (g : C.safe = true) (h : C.r/2+C.r/2 = C.r)
    (ht : t ∈ closedBall C.point (val C.r)) :
    ∃ b : Corner, (C.sectionBox b).Encloses t := by
  have h₀ (i : Fin 3) : ∃ b, (slab (C.times i) (C.r/2) b).Has (Certificate.row i t) := by
    apply half_cover
    · have hi : C.r < C.times i ∧ 88*(C.times i+C.r) ≤ scale :=
        of_decide_eq_true (all3_ok (Bool.and_eq_true_iff.mp g).2 i)
      omega
    rw [h,← coords,← map_sub]
    rw [mem_closedBall,dist_eq_norm,by_rows] at ht
    exact ht i
  obtain ⟨x,hx⟩ := h₀ 0
  obtain ⟨y,hy⟩ := h₀ 1
  obtain ⟨z,hz⟩ := h₀ 2
  refine ⟨(x,y,z),?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

end Switching.Certificate.Dyadic
