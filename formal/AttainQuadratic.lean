module
public import MCSSStatementBase

public import AttainPCShoot

@[expose] public section

/-! Centering an approximately affine derivative by the two endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


theorem Leg.match_quadratic {z : ℝ} (p : Leg F u a b) (hη : 0 ≤ η)
    (h : ∀ t ∈ Icc 0 p.h, |(act F u (p.g t)).2.1-B-D*t| ≤ η)
    (ha : |a.2.1-z| ≤ ε) (hb : |b.2.1-a.2.1| ≤ ε) :
    ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-(z+D*t*(t-p.h)/2)| ≤ 2*ε+2*η*p.h := by
  let f := fun t => (p.g t).2.1-B*t-D*t^2/2
  let g := fun t => (act F u (p.g t)).2.1-B-D*t
  have hc : ContinuousOn f (Icc 0 p.h) := by have := p.cont; unfold f; fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 p.h) : HasDerivAt f (g t) t := by
    have h₁ := hasDerivAt_id' t
    convert ((p.dy _ ht).fun_sub (h₁.const_mul B)).fun_sub
      (((h₁.fun_pow 2).const_mul D).div_const 2) using 1
    unfold g; ring
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 p.h) :
      |(p.g t).2.1-a.2.1-B*t-D*t^2/2| ≤ η*p.h := by
    have h₀ : Ioo 0 t ⊆ Ioo 0 p.h := Ioo_subset_Ioo_right ht.2
    have hf := mvtAbs ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) (d := g)
      (fun _ hx => hd _ (h₀ hx)) (fun _ hx => h _ (Ioo_subset_Icc_self (h₀ hx)))
    unfold f at hf
    rw [p.start,sub_zero] at hf
    convert hf.trans (mul_le_mul_of_nonneg_left ht.2 hη) using 2
    ring
  have h₂ := h₁ _ ⟨p.pos.le,le_rfl⟩
  rw [p.finish,abs_le] at h₂
  have h₃ : |B+D*p.h/2| *p.h ≤ ε+η*p.h := by
    rw [show |B+D*p.h/2| *p.h = |(B+D*p.h/2)*p.h| by rw [abs_mul,abs_of_pos p.pos],abs_le]
    constructor <;> linarith only [h₂,abs_le.mp hb]
  intro t ht
  have h₄ : |(B+D*p.h/2)*t| ≤ ε+η*p.h := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans h₃
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₄,abs_le.mp (h₁ t ht),abs_le.mp ha]

theorem Leg.center_quadratic (p : Leg F u a b) (hη : 0 ≤ η)
    (h : ∀ t ∈ Icc 0 p.h, |(act F u (p.g t)).2.1-B-D*t| ≤ η)
    (ha : |a.2.1-D*p.h^2/12| ≤ ε) (hb : |b.2.1-a.2.1| ≤ ε) :
    ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-Profile.quadratic D p.h t| ≤ 2*ε+2*η*p.h := by
  have he : Profile.quadratic D p.h = (fun t => D*p.h^2/12+D*t*(t-p.h)/2) := by
    ext t
    unfold Profile.quadratic
    ring
  rw [he]
  exact p.match_quadratic hη h ha hb

namespace Jet
variable (A : Jet J)

def offsetCoef := A.k₂*(1/J.ν)^2/12
def offset (x d : ℝ) := A.offsetCoef*x*d^2
def offsetCap := |A.offsetCoef|+1

theorem offset_pos : 0 < A.offsetCap := by unfold offsetCap; positivity

theorem offset_le (h : |x| ≤ r) : |A.offset x d| ≤ A.offsetCap*r*d^2 := by
  have hr := (abs_nonneg _).trans h
  rw [offset,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) h (abs_nonneg _) A.offset_pos.le)
    (sq_nonneg _)

theorem offset_delta : |A.offset (x+d) d-A.offset x d| = |A.offsetCoef| *|d| *d^2 := by
  rw [show A.offset (x+d) d-A.offset x d = A.offsetCoef*d*d^2 by unfold offset; ring,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]

theorem offset_start (hx : |x| ≤ R)
    (hv : |(activeFactor u)^2-(1/J.ν)^2| ≤ η) :
    |A.offset x d-A.k₂*(wt u)^2*x*(duration u d)^2/12| ≤ |A.k₂| *η*R*d^2/12 := by
  have h₁ : (wt u)^2*(duration u d)^2 = (activeFactor u)^2*d^2 := by
    rw [← mul_pow,← mul_pow]; exact congrArg (fun z => z^2) (live_factor u d)
  have h₂ : A.offset x d-A.k₂*(wt u)^2*x*(duration u d)^2/12 =
      A.k₂*((1/J.ν)^2-(activeFactor u)^2)*x*d^2/12 := by
    unfold offset offsetCoef
    linarith only [congrArg (fun z => A.k₂*x*z) h₁]
  rw [h₂,abs_div,abs_of_pos (by norm_num : (0:ℝ)<12),abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg d),abs_sub_comm]
  have hη := (abs_nonneg _).trans hv
  gcongr
end Jet

end Switching.Two
