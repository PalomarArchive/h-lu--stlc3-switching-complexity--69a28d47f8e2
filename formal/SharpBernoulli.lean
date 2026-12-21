module
public import MCSSStatementBase

public import SharpConstraints

@[expose] public section

/-! Finite-dimensional comparison for the two moments. Bernoulli's
inequality supplies precisely the missing linear coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem bernoulli_product (hk : 4 ≤ k) (i : Kind) (ht : 0 ≤ t) :
    1+(2*(k:ℝ)+1)*t ≤
      (1+t)^(2*k-1-i.j)*(1+(1+i.α)*t)^i.j := by
  let l := 2*k-1-i.j
  have hl : l+i.j+2 = 2*k+1 := by unfold l; have := i.jle; omega
  have he : (l:ℝ)+(i.j:ℝ)+2 = 2*(k:ℝ)+1 := by exact_mod_cast hl
  have hh : (l:ℝ)+i.j*(1+i.α) = 2*(k:ℝ)+1 := by linarith only [he,i.αj]
  have ha := i.αpos
  have hb : 0 ≤ (1+i.α)*t := by positivity
  have h₁ := one_add_mul_le_pow (by linarith only [ht] : -2 ≤ t) l
  have h₂ := one_add_mul_le_pow (by linarith only [hb] : -2 ≤ (1+i.α)*t) i.j
  apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [← hh]
  linarith only [show 0 ≤ (l:ℝ)*i.j*(1+i.α)*t^2 by positivity]

theorem bernoulli_scaled (hk : 4 ≤ k) (i : Kind) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hs : h*(1+t) ≤ 1) :
    h^(2*k+1)*(1+(2*(k:ℝ)+1)*t) ≤ 1 ∧
    h^(2*k+1)*(1+(2*(k:ℝ)+1)*t) ≤
      h^(i.j+2)*(1+(1+i.α)*t)^i.j := by
  have hp (n : ℕ) : h^n*(1+t)^n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hs
  constructor
  · apply le_trans _ (hp (2*k+1))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using one_add_mul_le_pow (by linarith : -2 ≤ t) (2*k+1)
  have ha := i.αpos
  apply le_trans (mul_le_mul_of_nonneg_left (bernoulli_product hk i ht) (by positivity))
  let l := 2*k-1-i.j
  have hl : 2*k+1 = (i.j+2)+l := by unfold l; have := i.jle; omega
  rw [hl,pow_add]
  have hh' := mul_le_mul_of_nonneg_left (hp l)
    (show 0 ≤ h^(i.j+2)*(1+(1+i.α)*t)^i.j by positivity)
  change h^(i.j+2)*h^l*((1+t)^l*(1+(1+i.α)*t)^i.j) ≤ _
  linarith only [hh']

/-- Nonzero peak. Here h is twice the peak divided by the nominal speed.
The slack variable t is normalized by h. -/
theorem moment_reduce {a b : ℝ} (hk : 4 ≤ k) (i : Kind) (hn : 0 < ν) (hR : 0 < R)
    (he : momentError ν k i R a b ≤ 0) :
    ∃ h t : ℝ, 0 < h ∧ 0 ≤ t ∧ h*(1+t) ≤ 1 ∧ R = ν/2*h ∧
      a*(1+i.α) = R^i.α*h*(1+(1+i.α)*t) ∧
      b*(2*(k:ℝ)+1) ≤ R^(2*k)*h*(1+(2*(k:ℝ)+1)*t) := by
  unfold momentError at he
  rw [max_le_iff,max_le_iff] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  let h := 2*R/ν
  have hh : 0 < h := by unfold h; positivity
  have heq : 2*R = ν*h := (mul_div_cancel₀ _ hn.ne').symm
  rw [heq,mul_assoc,sub_nonpos] at h₁ h₂ h₃
  have h₁' := (mul_le_mul_iff_right₀ hn).mp h₁
  have h₂' := (mul_le_mul_iff_right₀ hn).mp h₂
  have h₃' := (mul_le_mul_iff_right₀ hn).mp h₃
  let t := (a-h*(R^i.α/(1+i.α)))/(R^i.α*h)
  have hu := Real.rpow_pos_of_pos hR i.α
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁') (by positivity)
  have ha : a = h*(R^i.α/(1+i.α))+R^i.α*h*t := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity)]; ring
  refine ⟨h,t,hh,ht,?_,by linarith only [heq],?_,?_⟩
  · apply le_of_mul_le_mul_left _ hu
    linarith only [h₂',ha]
  · have := i.αpos
    rw [ha]; field_simp
  · have hh' : R^(i.rem k)*a =
        h*(R^(2*k)/(1+i.α))+R^(2*k)*h*t := by
      rw [ha,← i.rem_mul hk hR.le]; ring
    rw [hh'] at h₃'
    have h₄ : b ≤ h*(R^(2*k)/(2*(k:ℝ)+1))+R^(2*k)*h*t := by linarith only [h₃']
    apply (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ 2*(k:ℝ)+1)).trans
    exact le_of_eq (by field_simp)

theorem moment_optimal {a b : ℝ} (hk : 4 ≤ k) (i : Kind) (hn : 0 < ν) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (he : momentError ν k i R a b ≤ 0) :
    b ≤ Bstar ν k ∧ b*(Astar ν i)^i.j ≤ Bstar ν k*a^i.j := by
  have hp := Bstar_pos hn k
  have hu := Astar_pos hn i
  rcases hR.eq_or_lt with h|h
  · subst R
    unfold momentError at he
    have ht := (max_le_iff.mp (max_le_iff.mp he).2).2
    simp only [Real.zero_rpow (i.rem_pos hk).ne',mul_zero,zero_mul,zero_sub,mul_neg,neg_neg] at ht
    have hb : b ≤ 0 := nonpos_of_mul_nonpos_right ht hn
    exact ⟨hb.trans hp.le,(mul_nonpos_of_nonpos_of_nonneg hb (by positivity)).trans
      (by positivity)⟩
  obtain ⟨h',t,hh,ht,hs,hR',hA,hB⟩ := moment_reduce hk i hn h he
  obtain ⟨h₁,h₂⟩ := bernoulli_scaled hk i hh.le ht hs
  rw [hR',mul_pow] at hB
  have hb : b*(2*(k:ℝ)+1) ≤ (ν/2)^(2*k)*(h'^(2*k+1)*(1+(2*(k:ℝ)+1)*t)) := by
    rw [pow_succ]; linarith only [hB]
  constructor
  · rw [Bstar,le_div_iff₀ (by positivity)]
    exact hb.trans (mul_le_of_le_one_right (by positivity) h₁)
  · have ha' : a^i.j*(1+i.α)^i.j =
        (ν/2)^2*(h'^(i.j+2)*(1+(1+i.α)*t)^i.j) := by
      rw [← mul_pow,hA,mul_pow,mul_pow,i.moment_pow h.le,hR',mul_pow,pow_add]
      ring
    have h₃ := hb.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (ν/2)^2 by positivity)
    rw [Astar_pow hn.le,Bstar]
    have hα := i.αpos
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₄,congrArg (fun q => (ν/2)^(2*k)*q) ha']

end Switching.Two
