module
public import MCSSStatementBase

public import DyadicArithmetic
public import DyadicSeries

@[expose] public section

/-! Pointwise enclosures for the original two matrices. Only the
last three components must be stored. The homogeneous coordinate is
kept separately to distinguish points from tangent vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}
variable {A₀ B₀ F₀ : Box}

structure Vec where
  x : Box
  y : Box
  z : Box

namespace Vec

def zero : Vec := ⟨.zero,.zero,.zero⟩
def add (u v : Vec) : Vec := ⟨u.x.add v.x,u.y.add v.y,u.z.add v.z⟩
def quo (u : Vec) (n : ℕ) : Vec := ⟨u.x.quo n,u.y.quo n,u.z.quo n⟩
def pad (u : Vec) (n : ℕ) : Vec := ⟨u.x.pad n,u.y.pad n,u.z.pad n⟩
def upper (u : Vec) := u.x.upper+u.y.upper+u.z.upper

def Has (u : Vec) (p : Col) : Prop := u.x.Has (p 1) ∧ u.y.Has (p 2) ∧ u.z.Has (p 3)

variable {u v : Vec}

theorem Has.add (hu : u.Has p) (hv : v.Has q) : (u.add v).Has (p+q) :=
  ⟨hu.1.add hv.1,hu.2.1.add hv.2.1,hu.2.2.add hv.2.2⟩

theorem Has.quo (hu : u.Has p) (hn : 0 < n) :
    (u.quo n).Has ((n:ℝ)⁻¹ • p) := by
  have h (i : Fin 4) : ((n:ℝ)⁻¹ • p) i = p i / n := by
    rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [Has,h,h,h]
  exact ⟨hu.1.quo hn,hu.2.1.quo hn,hu.2.2.quo hn⟩

theorem Has.norm (hu : u.Has p) (h₀ : p 0 = 0) : ‖p‖ ≤ val u.upper := by
  rw [Vec.upper,val_add,val_add,pi_norm_le_iff_of_nonneg (by
    exact add_nonneg (add_nonneg (val_nonneg _) (val_nonneg _)) (val_nonneg _))]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |p 0| ≤ _
    rw [h₀,abs_zero]
    exact add_nonneg (add_nonneg (val_nonneg _) (val_nonneg _)) (val_nonneg _)
  · exact hu.1.upper.trans (by linarith [val_nonneg u.y.upper,val_nonneg u.z.upper])
  · exact hu.2.1.upper.trans (by linarith [val_nonneg u.x.upper,val_nonneg u.z.upper])
  · exact hu.2.2.upper.trans (by linarith [val_nonneg u.x.upper,val_nonneg u.y.upper])

theorem Has.pad (hu : u.Has p) (h : ‖q-p‖ ≤ val n) : (u.pad n).Has q := by
  have h₁ (i : Fin 4) : |q i - p i| ≤ val n := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (q-p) i).trans h
  exact ⟨hu.1.pad (h₁ 1),hu.2.1.pad (h₁ 2),hu.2.2.pad (h₁ 3)⟩

end Vec

def action (A B F : Box) (v : Vec) : Vec :=
  let d := B.add A.neg
  let t := A.add B
  let yy := (A.scl 13).add (B.scl 5).neg
  let yz := (A.scl 97).add (B.scl 81).neg
  let zz := (A.scl 53).add (B.scl 49).neg
  ⟨d.mul (F.add (v.z.scl 87).neg),
    ((((t.scl 2).mul v.x).add (yy.mul v.y)).add (yz.mul v.z)).quo 2,
    ((d.mul ((v.x.scl 2).add v.y)).add (zz.mul v.z)).quo 2⟩

theorem formula (a b : ℝ) (p : Col) :
    coeff a b *ᵥ p = ![0,(b + -a)*(p 0 + -(87*p 3)),
      (2*(a+b)*p 1+(13*a + -(5*b))*p 2+(97*a + -(81*b))*p 3)/2,
      ((b + -a)*(2*p 1+p 2)+(53*a + -(49*b))*p 3)/2] := by
  funext i
  fin_cases i <;> norm_num [coeff,Matrix.mulVec,dotProduct,Fin.sum_univ_four,minus,plus] <;> ring

theorem action_ok {v : Vec} (ha : A₀.Has a) (hb : B₀.Has b)
    (hf : F₀.Has (p 0)) (hv : v.Has p) :
    (action A₀ B₀ F₀ v).Has (coeff a b *ᵥ p) := by
  rw [formula]
  have hd := hb.add ha.neg
  have h₁ := hd.mul (hf.add (hv.2.2.scl 87).neg)
  have h₂ := (((((ha.add hb).scl 2).mul hv.1).add
    (((ha.scl 13).add (hb.scl 5).neg).mul hv.2.1)).add
      (((ha.scl 97).add (hb.scl 81).neg).mul hv.2.2)).quo (by decide : 0 < 2)
  have h₃ := ((hd.mul ((hv.1.scl 2).add hv.2.1)).add
    (((ha.scl 53).add (hb.scl 49).neg).mul hv.2.2)).quo (by decide : 0 < 2)
  push_cast at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Switching.Certificate.Dyadic
