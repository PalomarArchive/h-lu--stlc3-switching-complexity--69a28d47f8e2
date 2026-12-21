module
public import MCSSStatementBase

public import AttainCircuit

@[expose] public section

/-! Exact conversion from horizontal radius to elapsed time and from
cells per arm to the switch budget. -/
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


namespace Shape
variable (J : Shape F k)
def nominal := J.ν/4
def density (i : Kind) (x : ℝ) := x*J.nominal^(gamma k i)/(2*i.m)
theorem nominal_pos : 0 < J.nominal := div_pos J.νpos (by norm_num)
theorem nominal_time : 4/J.ν*J.nominal = 1 := by
  have := J.νpos; unfold nominal; field_simp
theorem density_pos (i : Kind) (hx : 0 < x) : 0 < J.density i x :=
  div_pos (mul_pos hx (Real.rpow_pos_of_pos J.nominal_pos _)) (mul_pos (by norm_num) i.mpos)
theorem density_count (i : Kind) (x : ℝ) :
    2*(i.m*J.density i x) = x*J.nominal^(gamma k i) := by
  have := i.mpos; unfold density; field_simp
theorem density_pow (i : Kind) (x : ℝ) :
    (J.density i x)^i.power = x^i.power*J.nominal^(timePower k i)/(2*i.m)^i.power := by
  have hp : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  rw [density,div_pow,mul_pow,← Real.rpow_mul_natCast J.nominal_pos.le,gamma,
    div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]
end Shape

namespace Jet
variable (A : Jet J)
theorem gain_scale : 2*A.armGain*J.nominal^(2*k+1) = A.depth := by
  have := J.νpos
  rw [armGain,depth,Rstar,Bstar,Shape.nominal,div_pow,div_pow,show (4:ℝ) = 2*2 by norm_num,
    mul_pow,pow_succ J.ν,pow_succ (2:ℝ) (2*k)]
  field_simp

theorem cost_scale (i : Kind) (hx : 0 < x) :
    2*A.armCost i (J.density i x)*J.nominal^(2*k+1) =
      A.depth*(A.threshold i/x)^i.power := by
  have hv := J.νpos
  have ht := J.nominal_pos
  have hm := i.mpos
  have ha := i.αpos
  have hb := Bstar_pos hv k
  have hd := A.dpos
  rw [armCost,initialCost,J.density_pow,div_pow (A.threshold i),A.threshold_pow,
    criticalPower,depth,Rstar,Astar_pow hv.le,← i.scale_eq J.order,
    pow_add J.nominal,pow_add (2:ℝ)]
  field_simp
  unfold Shape.nominal
  cases i <;> norm_num [Kind.j,Kind.power] <;> ring_nf <;> field_simp

theorem price_scale (i : Kind) (hx : A.threshold i < x) :
    -(2*A.armPrice i (J.density i x))*J.nominal^(2*k+1) =
      radiusProfile A.depth (A.threshold i) i.power x := by
  have ht := A.threshold_pos i
  have hx' := ht.trans hx
  have h : (A.threshold i/x)^i.power < 1 :=
    pow_lt_one₀ (div_pos ht hx').le ((div_lt_one hx').mpr hx) (kind_pos i).ne'
  rw [profile_pos_formula hx',max_eq_right (sub_nonneg.mpr h.le),armPrice]
  linarith only [A.gain_scale,A.cost_scale i hx']
end Jet

end Switching.Two
