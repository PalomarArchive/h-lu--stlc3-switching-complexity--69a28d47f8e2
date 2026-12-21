module
public import MCSSStatementBase

public import AttainBlock

@[expose] public section

/-! Discrete near-optimal density. On each half axis use constant
density c*y^α on a block with outer endpoint y. Its budget and its
cost both involve the same right sum. The initial block is positive
even though the limiting density vanishes at the origin. -/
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


theorem Kind.left_integral (i : Kind) (hx : 0 ≤ x) (hxy : x < y) :
    x^i.α*(y-x) ≤ i.anti y-i.anti x := by
  obtain ⟨t,ht,he⟩ := mvt hxy i.cont_anti.continuousOn (d := fun z => z^i.α)
    (fun _ h => i.danti (hx.trans_lt h.1))
  rw [he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx ht.1.le i.αpos.le)
    (sub_nonneg.mpr hxy.le)

theorem Kind.density_cost (i : Kind) (hD : 0 < D) (hy : 0 < y) (M x : ℝ) :
    M*y^2*(y-x)/(D*y^i.α)^i.power = M/D^i.power*(y^i.α*(y-x)) := by
  have h := i.moment_pow hy.le
  rw [Kind.j,pow_succ] at h
  rw [mul_pow,← h]
  have : 0 < y^i.α := Real.rpow_pos_of_pos hy _
  field_simp

def Arms (A : Jet J) (i : Kind) (D x s : ℝ) :=
  Rate A i 0 x (i.m*D*s) (A.initialCost i/D^i.power*s) ∧
  Rate A i (-x) 0 (i.m*D*s) (A.initialCost i/D^i.power*s)

theorem Arms.snoc (h : Arms A i D x s) (hD : 0 < D)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (ht : s+y^i.α*(y-x) ≤ t) :
    Arms A i D y t := by
  have hy₀ := hx.trans_lt hxy
  have hρ : 0 < D*y^i.α := mul_pos hD (Real.rpow_pos_of_pos hy₀ _)
  have h₁ := Rate.block A i hρ hxy (by rw [abs_of_nonneg hx]; exact hxy.le)
    (by rw [abs_of_pos hy₀]) (Or.inr hx) hy
  have h₂ := Rate.block A i hρ (neg_lt_neg hxy) (by rw [abs_neg,abs_of_pos hy₀])
    (by rw [abs_neg,abs_of_nonneg hx]; exact hxy.le) (Or.inl (neg_nonpos.mpr hx)) hy
  rw [show -x- -y = y-x by ring] at h₂
  rw [i.density_cost hD hy₀] at h₁ h₂
  have hm := mul_le_mul_of_nonneg_left ht (mul_pos i.mpos hD).le
  have hz := mul_le_mul_of_nonneg_left ht (div_pos (A.initial_pos i) (pow_pos hD i.power)).le
  exact ⟨(h.1.add h₁).mono (by linarith only [hm]) (by linarith only [hz]),
    (h₂.add h.2).mono (by linarith only [hm]) (by linarith only [hz])⟩

theorem Arms.uniform (A : Jet J) (i : Kind) (hD : 0 < D) (hd : 0 < d) :
    ∀ n : ℕ, (n:ℝ)*d ≤ 1 →
      Arms A i D (n*d) (i.anti (n*d)+d*((n:ℝ)*d)^i.α) := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa [Arms,i.anti_zero,Real.zero_rpow i.αpos.ne'] using
      And.intro (Rate.refl A i 0) (Rate.refl A i 0)
  | succ n ih =>
    intro h
    have hx : 0 ≤ (n:ℝ)*d := by positivity
    have hxy : (n:ℝ)*d < (n.succ:ℝ)*d := by push_cast; linarith
    apply (ih (hxy.le.trans h)).snoc hD hx hxy h
    have h₁ := i.left_integral hx hxy
    have h₂ : (n.succ:ℝ)*d-(n:ℝ)*d = d := by push_cast; ring
    rw [h₂] at h₁ ⊢
    linarith only [h₁]

theorem Arms.approx (A : Jet J) (i : Kind) (hD : 0 < D) (he : 0 < ε) :
    ∃ s : ℝ, Arms A i D 1 s ∧
      i.m*D*s ≤ i.m*D/(1+i.α)+ε ∧
      A.initialCost i/D^i.power*s ≤ A.initialCost i/D^i.power/(1+i.α)+ε := by
  have h₁ := mul_pos i.mpos hD
  have h₂ := div_pos (A.initial_pos i) (pow_pos hD i.power)
  let K := i.m*D+A.initialCost i/D^i.power
  have hk : 0 < K := add_pos h₁ h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (K/ε)
  have hn' : (0:ℝ) < n := (div_pos hk he).trans hn
  have hd := one_div_pos.mpr hn'
  have hm : K*(1/n) ≤ ε := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn']
    linarith only [(div_lt_iff₀ he).mp hn]
  have h := Arms.uniform A i hD hd n (by rw [mul_one_div_cancel hn'.ne'])
  rw [mul_one_div_cancel hn'.ne',i.anti_mem zero_le_one,Real.one_rpow,one_mul,mul_one] at h
  unfold K at hm
  refine ⟨_,h,?_,?_⟩
  · rw [mul_add,← mul_div_assoc,mul_one]
    linarith only [hm,mul_pos h₂ hd]
  · rw [mul_add,← mul_div_assoc,mul_one]
    linarith only [hm,mul_pos h₁ hd]


namespace Jet
variable (A : Jet J)
def armCost (i : Kind) (D : ℝ) := A.initialCost i/((1+i.α)^i.j*D^i.power)
def armGain := A.d/J.ν/(2*(k:ℝ)+1)
def armPrice (i : Kind) (D : ℝ) := A.armCost i D-A.armGain

theorem arm_pos (i : Kind) (hD : 0 < D) : 0 < A.armCost i D := by
  have := A.initial_pos i
  have := i.αpos
  unfold armCost; positivity
theorem gain_pos : 0 < A.armGain := by
  have := J.νpos
  have := A.dpos
  unfold armGain; positivity

theorem optimal_arms (i : Kind) (hD : 0 < D) :
    Rate A i 0 1 (i.m*D) (A.armCost i D) ∧ Rate A i (-1) 0 (i.m*D) (A.armCost i D) := by
  have ha := i.αpos
  let X := D*(1+i.α)
  have hx : 0 < X := by unfold X; positivity
  have h₁ : i.m*X/(1+i.α) = i.m*D := by
    unfold X; rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  have h₂ : A.initialCost i/X^i.power/(1+i.α) = A.armCost i D := by
    rw [armCost]
    unfold X
    rw [mul_pow,Kind.j,pow_succ (1+i.α)]
    field_simp
  constructor <;> apply Rate.limit <;> intro ε he <;>
    obtain ⟨s,hs,hm,hz⟩ := Arms.approx A i hx he <;> rw [h₁] at hm <;> rw [h₂] at hz
  · exact ⟨_,_,hs.1,hm,hz⟩
  · exact ⟨_,_,hs.2,hm,hz⟩
end Jet

end Switching.Two
