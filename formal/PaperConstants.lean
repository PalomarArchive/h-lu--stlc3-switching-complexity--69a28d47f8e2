module
public import MCSSStatementBase

public import PaperLaw
public import PaperFamily
public import PaperQuadData

@[expose] public section

/-! Numerical simplifications shared by the different recovery proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology

def TableLaw (F : Pair) (k : ℕ) (c ν ν₁ β d : ℝ) : Prop :=
  ∀ i : Kind, SharpLaw F i.allows (gamma k i) (2*k+1) i.power
    (Rstar ν d k) (Cstar ν d (price c ν ν₁ β i) k i)

theorem TableLaw.affine (p : TableLaw Affine.fields 4 (3/2) (2/3) (-17/3) (3/2)
    (369589791/1120)) :
    SharpLaw Affine.fields End 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpLaw Affine.fields PC (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) := by
  have h := And.intro (p .ends) (p .interval)
  simp only [Cstar,criticalPower,Astar_pow (by norm_num : (0:ℝ) ≤ 2/3)] at h
  norm_num [Rstar,Bstar,price,
    unitPrice,Kind.m,Kind.power,Kind.α,Kind.j,timePower,Kind.allows,one_div,
    gamma_ends (k := 4) (by decide),gamma_pc (k := 4) (by decide)] at h ⊢
  exact h

theorem TableLaw.quadratic (p : TableLaw Quadratic.fields 4 1 (1/2) (1/8) 1 (7/16)) :
    SharpLaw Quadratic.fields End 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpLaw Quadratic.fields PC (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) := by
  have h := And.intro (p .ends) (p .interval)
  have he : Cstar (1/2) (7/16) (1/12) 4 .ends = 9216*Real.sqrt 35/175 := by
    apply (pow_left_inj₀ (Cstar_pos (by norm_num) (by norm_num) (by norm_num) 4 .ends).le
      (by positivity) (kind_pos .ends).ne').mp
    rw [Cstar_pow (by norm_num) (by norm_num) (by norm_num),criticalPower,Astar_pow (by norm_num)]
    norm_num [Bstar,Kind.m,Kind.power,Kind.α,Kind.j,timePower,div_pow,mul_pow,Real.sq_sqrt]
  have hp : Cstar (1/2) (7/16) (1/46080) 4 .interval = 20*Real.sqrt 7/49 := by
    apply (pow_left_inj₀ (Cstar_pos (by norm_num) (by norm_num) (by norm_num) 4 .interval).le
      (by positivity) (kind_pos .interval).ne').mp
    rw [Cstar_pow (by norm_num) (by norm_num) (by norm_num),criticalPower,Astar_pow (by norm_num)]
    have hq : (Real.sqrt 7)^4 = 49 := by
      rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num
    norm_num [Bstar,Kind.m,Kind.power,Kind.α,Kind.j,timePower,div_pow,mul_pow,hq]
  norm_num [price,unitPrice,Rstar,Bstar,he,hp,Kind.allows,Kind.power,
    gamma_ends (k := 4) (by decide),gamma_pc (k := 4) (by decide)] at h ⊢
  exact h

theorem TableLaw.family (k : ℕ) (hk : 4 ≤ k) (p : TableLaw (Family.fields k) k 1 (1/2)
    (1/2) 1 1) :
    SharpLaw (Family.fields k) End ((k:ℝ)-2) (2*k+1) 2
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    SharpLaw (Family.fields k) PC (((k:ℝ)-3)/2) (2*k+1) 4
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) := by
  have h := And.intro (p .ends) (p .interval)
  norm_num [price,unitPrice,Rstar,Bstar,Kind.allows,Kind.power,gamma_ends hk,gamma_pc hk] at h
  rw [Family.constant_eq _ _ (by norm_num),Family.constant_eq _ _ (by norm_num)] at h
  exact h

end Switching.Two.Paper
