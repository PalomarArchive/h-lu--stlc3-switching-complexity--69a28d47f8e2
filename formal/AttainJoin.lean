module
public import MCSSStatementBase

public import AttainCross

@[expose] public section

/-! The two rising arms and the single crossing have nominal total time
4R/ν. Uniform continuity absorbs the small error in the returned abscissa. -/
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
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


theorem Shape.clock_identity (J : Shape F k) : 1/J.v 0+2+1/J.v 0 = 4/J.ν := by
  have := J.vpos
  rw [Shape.ν,div_div_eq_mul_div,Shape.p₀,wt]
  field_simp
  ring

theorem join_tune (J : Shape F k) (i : Kind) (m Z : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-1| ≤ δ →
      1/2 ≤ s ∧ s ≤ 2 ∧
      (1/J.v 0+δ)+(1+s)+(1/J.v 0+δ)*s ≤ 4/J.ν+ε ∧
      (m+δ)+δ+(m+δ)/s^(gamma k i) ≤ 2*m+ε ∧
      (Z+δ)+δ+(Z+δ)*s^(2*k+1) ≤ 2*Z+ε := by
  let f := fun p : Plane => (1/J.v 0+p.2)+(1+p.1)+(1/J.v 0+p.2)*p.1
  let g := fun p : Plane => (m+p.2)+p.2+(m+p.2)/p.1^(gamma k i)
  let h := fun p : Plane => (Z+p.2)+p.2+(Z+p.2)*p.1^(2*k+1)
  let a : Plane := (1,0)
  have hf : ContinuousAt f a := by unfold f; fun_prop
  have hg : ContinuousAt g a := by
    have hv : Continuous (fun p : Plane => p.1^(gamma k i)) :=
      (Real.continuous_rpow_const (gamma_pos J.order i).le).comp continuous_fst
    exact (show ContinuousAt (fun p : Plane => m+p.2+p.2) a by fun_prop).add
      ((show ContinuousAt (fun p : Plane => m+p.2) a by fun_prop).div hv.continuousAt
        (by simp [a]))
  have hh : ContinuousAt h a := by unfold h; fun_prop
  have h₁ := hf.eventually (gt_mem_nhds (show f a < 4/J.ν+ε by
    simp only [a,f,add_zero,mul_one]; linarith only [he,J.clock_identity]))
  have h₂ := hg.eventually (gt_mem_nhds (show g a < 2*m+ε by
    simp only [a,g,add_zero,Real.one_rpow,div_one]; linarith only [he]))
  have h₃ := hh.eventually (gt_mem_nhds (show h a < 2*Z+ε by
    simp only [a,h,add_zero,one_pow,mul_one]; linarith only [he]))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h₁.and (h₂.and h₃))
  let δ := min r (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ r := min_le_left _ _
  have hδ' : δ ≤ 1/2 := min_le_right _ _
  refine ⟨δ,hd,?_⟩
  intro s hs
  have h₄ := hb (show (s,δ) ∈ closedBall a r by
    simp only [mem_closedBall,dist_eq_norm,a,Prod.mk_sub_mk,sub_zero,norm_prod_le_iff,
      Real.norm_eq_abs,abs_of_pos hd]
    exact ⟨hs.trans hδ,hδ⟩)
  exact ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2],
    h₄.1.le,h₄.2.1.le,h₄.2.2.le⟩

namespace Jet
variable (A : Jet J)

theorem price_right (i : Kind) (D : ℝ) (hx : b.1 = R)
    (hz : A.inc 0 b ≤ (A.armCost i D+δ)*R^(2*k+1)) :
    b.2.2 ≤ (A.armPrice i D+δ)*R^(2*k+1) := by
  simp only [inc,hx,Prod.fst_zero,Prod.snd_zero,Kind.antiHigh,zero_pow (by omega : 2*k+1 ≠ 0),
    zero_div,sub_zero] at hz
  rw [armPrice,armGain]
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

theorem price_left (i : Kind) (D : ℝ) (hx : a.1 = -R) (hy : b.1 = 0)
    (hz : A.inc a b ≤ (A.armCost i D+δ)*R^(2*k+1)) :
    b.2.2-a.2.2 ≤ (A.armPrice i D+δ)*R^(2*k+1) := by
  simp only [inc,hx,hy,Kind.antiHigh,zero_pow (by omega : 2*k+1 ≠ 0),
    zero_div,Odd.neg_pow (show Odd (2*k+1) from ⟨k,rfl⟩)] at hz
  rw [armPrice,armGain]
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]
end Jet

end Switching.Two
