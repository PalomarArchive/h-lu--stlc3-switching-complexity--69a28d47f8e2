import SharpLaw

/-! Theorem 1.2 and Corollary 6.1 of the frozen manuscript. The visible
exponents are the exponent of the minimum, that of the radius, and
the power j-1 in the positive part of the profile, respectively. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}


theorem Affine.tangent : Tangent presentation.out := by
  apply coord.tangent
  · norm_num [coord,H]
  · norm_num [coord,Px]
  · norm_num [coord,Pe]

theorem Quadratic.tangent : Tangent presentation.out := by
  apply coord.tangent <;> norm_num [coord,H,S]

theorem Family.tangent (k : ℕ) : Tangent (presentation k).out := by
  apply coord.tangent <;> norm_num [coord]

theorem Affine.sharp :
    SharpLaw Affine.fields End 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpLaw Affine.fields PC (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) := by
  obtain ⟨J,A,hr,hc,hp⟩ := table
  have h := And.intro (presentation.sharp_law A .ends tangent)
    (presentation.sharp_law A .interval tangent)
  norm_num [hr,hc,hp,Kind.allows,Kind.power,gamma_ends (k := 4) (by decide),
    gamma_pc (k := 4) (by decide)] at h ⊢
  exact h

theorem Quadratic.sharp :
    SharpLaw Quadratic.fields End 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpLaw Quadratic.fields PC (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) := by
  obtain ⟨J,A,hr,hc,hp⟩ := table
  have h := And.intro (presentation.sharp_law A .ends tangent)
    (presentation.sharp_law A .interval tangent)
  norm_num [hr,hc,hp,Kind.allows,Kind.power,gamma_ends (k := 4) (by decide),
    gamma_pc (k := 4) (by decide)] at h ⊢
  exact h

theorem theorem12 :
    (SharpLaw Affine.fields End 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpLaw Affine.fields PC (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4))) ∧
    (SharpLaw Quadratic.fields End 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpLaw Quadratic.fields PC (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49)) :=
  ⟨Affine.sharp,Quadratic.sharp⟩

theorem Cstar_factored (hν : 0 < ν) (hd : 0 < d) (hK : 0 < M) (k : ℕ) (i : Kind) :
    Cstar ν d M k i =
      i.m*2^(gamma k i)*(M*(Astar ν i)^i.j/(d*Bstar ν k))^((i.power:ℝ)⁻¹) := by
  have hm := i.mpos
  have hA := Astar_pos hν i
  have hB := Bstar_pos hν k
  have hp : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  apply (pow_left_inj₀ (Cstar_pos hν hd hK k i).le (by positivity) (kind_pos i).ne').mp
  rw [Cstar_pow hν hd hK,mul_pow,mul_pow,Real.rpow_inv_natCast_pow (by positivity)
    (kind_pos i).ne',← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),gamma,
    div_mul_cancel₀ _ hp.ne',Real.rpow_natCast,criticalPower]
  ring

namespace Family
def radiusConstant (k : ℕ) := (1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)/2^(2*k+1)
def switchConstant (k : ℕ) (i : Kind) (K : ℝ) :=
  i.m*2^(gamma k i)*(K*((1/4:ℝ)^i.α/(1+i.α))^i.j/
    ((1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)))^((i.power:ℝ)⁻¹)

theorem constant_eq (k : ℕ) (i : Kind) (hK : 0 < M) :
    Cstar (1/2) 1 M k i = switchConstant k i M := by
  rw [Cstar_factored (by norm_num) one_pos hK,Astar,Bstar,one_mul,switchConstant,
    show (1/2:ℝ)/2 = 1/4 by norm_num]

theorem sharp (k : ℕ) (hk : 4 ≤ k) :
    SharpLaw (fields k) End ((k:ℝ)-2) (2*k+1) 2
      (radiusConstant k) (switchConstant k .ends (1/12)) ∧
    SharpLaw (fields k) PC (((k:ℝ)-3)/2) (2*k+1) 4
      (radiusConstant k) (switchConstant k .interval (1/2880)) := by
  obtain ⟨J,A,hν,hd,he,hp,hr⟩ := table k hk
  have h := And.intro ((presentation k).sharp_law A .ends (tangent k))
    ((presentation k).sharp_law A .interval (tangent k))
  rw [hr,Jet.threshold,Jet.threshold,hν,hd,he,hp,constant_eq _ _ (by norm_num),
    constant_eq _ _ (by norm_num),gamma_ends hk,gamma_pc hk] at h
  exact h
end Family

#print axioms theorem12
#print axioms Family.sharp

end Switching.Two
