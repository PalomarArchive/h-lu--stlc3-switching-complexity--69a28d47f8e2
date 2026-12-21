module

public import AuxSeed.SharpVariation
public import AuxSeed.TwoOrders
public import AuxSeed.TwoVertical

@[expose] public section

/-! Static data. The clock used for the local flow has dx/dt = u.
The nominal speed in active time is ν = v(0)/p₀. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}

namespace Kind
def j (i : Kind) := i.power+1
def m : Kind → ℝ
  | .ends => 2
  | .interval => 1
def α (i : Kind) : ℝ := 2/(i.j:ℝ)
theorem jpos (i : Kind) : 0 < (i.j:ℝ) := by unfold j; positivity
theorem mpos (i : Kind) : 0 < i.m := by cases i <;> norm_num [m]
theorem αpos (i : Kind) : 0 < i.α := by have := i.jpos; unfold α; positivity
theorem αj (i : Kind) : i.α*i.j = 2 := div_mul_cancel₀ _ i.jpos.ne'
theorem moment_pow (i : Kind) (hx : 0 ≤ x) : (x^i.α)^i.j = x^2 := by
  rw [← Real.rpow_mul_natCast hx,i.αj,Real.rpow_two]
theorem jle (i : Kind) : i.j ≤ 5 := by cases i <;> decide
theorem αle (i : Kind) : i.α ≤ 1 := by cases i <;> norm_num [α,j,power]
theorem scale_eq (i : Kind) (hk : 4 ≤ k) :
    i.j+2+timePower k i = 2*k+1 := by
  unfold timePower j
  rcases i.exp with h|h <;> omega
end Kind

theorem gamma_pos (hk : 4 ≤ k) (i : Kind) : 0 < gamma k i := by
  have := timePower_pos hk i
  have := kind_pos i
  unfold gamma
  positivity

def Astar (ν : ℝ) (i : Kind) := (ν/2)^i.α/(1+i.α)
def Bstar (ν : ℝ) (k : ℕ) := (ν/2)^(2*k)/(2*(k:ℝ)+1)
def Rstar (ν d : ℝ) (k : ℕ) := d*Bstar ν k/2^(2*k+1)
def criticalPower (ν d K : ℝ) (k : ℕ) (i : Kind) :=
  i.m^i.power * 2^(timePower k i) * (K*(Astar ν i)^i.j)/(d*Bstar ν k)
def Cstar (ν d K : ℝ) (k : ℕ) (i : Kind) :=
  (criticalPower ν d K k i)^((i.power:ℝ)⁻¹)

theorem Astar_pos (hx : 0 < x) (i : Kind) : 0 < Astar x i := by
  have := i.αpos; unfold Astar; positivity
theorem Bstar_pos (hx : 0 < x) (k : ℕ) : 0 < Bstar x k := by unfold Bstar; positivity
theorem Astar_pow (hx : 0 ≤ x) (i : Kind) :
    (Astar x i)^i.j = (x/2)^2/(1+i.α)^i.j := by
  rw [Astar,div_pow,i.moment_pow (by positivity)]

theorem critical_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (k : ℕ) (i : Kind) :
    0 < criticalPower x y z k i := by
  have := Astar_pos hx i
  have := Bstar_pos hx k
  have := i.mpos
  unfold criticalPower; positivity

theorem Cstar_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (k : ℕ) (i : Kind) :
    0 < Cstar x y z k i :=
  Real.rpow_pos_of_pos (critical_pos hx hy hz k i) _

theorem Cstar_pow (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (k : ℕ) (i : Kind) :
    (Cstar x y z k i)^i.power = criticalPower x y z k i :=
  Real.rpow_inv_natCast_pow (critical_pos hx hy hz k i).le (kind_pos i).ne'

/-- Leading vertical coefficients on w=0. The bound need only hold
in neighborhoods depending on ε. The constant in the higher power of e
is independent of ε, and p multiplies the e² term even at p=0. -/
def VerticalJet (F : Pair) (k : ℕ) (β d : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (0:Plane), ∀ u, PC u →
    |(act F u (q.1,q.2,0)).2.2 - wt u*(β*q.2^2-d*|q.1|^(2*k))| ≤
      ε*(wt u*q.2^2+|q.1|^(2*k)) + K*|q.2|^(k+1)

structure Jet (J : Shape F k) where
  β : ℝ
  d : ℝ
  dv : ℝ
  βpos : 0 < β
  dpos : 0 < d
  dnz : dv ≠ 0
  smoothB : ContDiffAt ℝ 1 J.B 0
  smoothv : ContDiffAt ℝ 1 J.v 0
  deriv : HasDerivAt J.v dv 0
  vertical : VerticalJet F k β d

namespace Shape
variable (J : Shape F k)
def p₀ := wt (J.v 0)
def ν := J.v 0/J.p₀
def c₀ := J.B 0 * J.p₀
def k₁ := J.B 0 * (1-J.v 0)

theorem B₀ : J.B 0 ∈ Icc (1:ℝ) 3 :=
  (J.localB 0 (by simpa using J.pos.le)).2
theorem v₀ : J.v 0 ∈ Icc (1/4:ℝ) (3/4) :=
  (J.localv 0 (by simpa using J.pos.le)).2
theorem Bpos : 0 < J.B 0 := by linarith [J.B₀.1]
theorem vpos : 0 < J.v 0 := by linarith [J.v₀.1]
theorem vlt : J.v 0 < 1 := by linarith [J.v₀.2]
theorem ppos : 0 < J.p₀ := by unfold p₀ wt; linarith [J.vpos]
theorem plt : J.p₀ < 1 := by unfold p₀ wt; linarith [J.vlt]
theorem νpos : 0 < J.ν := div_pos J.vpos J.ppos
theorem νlt : J.ν < 1 := by
  rw [ν,div_lt_iff₀ J.ppos]; unfold p₀ wt; linarith [J.vlt]
theorem cpos : 0 < J.c₀ := mul_pos J.Bpos J.ppos
theorem cν : J.c₀*J.ν = J.B 0*J.v 0 := by
  rw [c₀,ν,mul_assoc,mul_div_cancel₀ _ J.ppos.ne']
theorem k₁pos : 0 < J.k₁ := mul_pos J.Bpos (sub_pos.mpr J.vlt)
theorem k₁eq : J.k₁ = 2*J.c₀*(1-J.ν) := by
  rw [mul_sub,mul_one,mul_assoc,J.cν,c₀,p₀,wt,k₁]; ring
end Shape

namespace Jet
variable (A : Jet J)
def k₂ := J.B 0*A.dv*J.v 0/J.p₀^2
def ν₁ := A.dv/(2*J.p₀^2)
def K : Kind → ℝ
  | .ends => A.β*J.k₁^2/12
  | .interval => A.β*A.k₂^2/720

theorem k₂eq : A.k₂ = 2*J.c₀*J.ν*A.ν₁ := by
  rw [mul_assoc 2 J.c₀,J.cν,k₂,ν₁]
  ring
theorem k₂nz : A.k₂ ≠ 0 := div_ne_zero
  (mul_ne_zero (mul_ne_zero J.Bpos.ne' A.dnz) J.vpos.ne') (pow_ne_zero _ J.ppos.ne')
theorem Kpos (i : Kind) : 0 < A.K i := by
  have := A.βpos
  have := J.k₁pos
  have := A.k₂nz
  cases i <;> unfold K <;> positivity
def depth := Rstar J.ν A.d k
def threshold (i : Kind) := Cstar J.ν A.d (A.K i) k i
theorem depth_pos : 0 < A.depth := by
  have := A.dpos
  have := Bstar_pos J.νpos k
  unfold depth Rstar; positivity
theorem threshold_pos (i : Kind) : 0 < A.threshold i :=
  Cstar_pos J.νpos A.dpos (A.Kpos i) k i
theorem threshold_pow (i : Kind) : A.threshold i ^ i.power =
    criticalPower J.ν A.d (A.K i) k i :=
  Cstar_pow J.νpos A.dpos (A.Kpos i) k i
end Jet

end ProofSeedSwitching.Two
