module
public import MCSSStatementBase

public import PaperSimple

@[expose] public section

/-! Integer rounding at L=T/4 and the elementary large fixed
multiplier for the two Section 3 constructions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}

def simpleRate (k : ℕ) (c ν ν₁ β d : ℝ) (i : Kind) :=
  1+2*simplePrice c ν ν₁ β i/(d*Bstar ν k)

def simpleRadius (k : ℕ) (ν d : ℝ) := d*Bstar ν k/4/4^(2*k+1)

def simpleCount (k : ℕ) (i : Kind) (μ T : ℝ) : ℕ :=
  (match i with | .ends => 2 | .interval => 1) * blocks k i μ (T/4) + 3

theorem simpleCount_eq (k : ℕ) (i : Kind) (μ T : ℝ) :
    (simpleCount k i μ T:ℝ) = i.m*blocks k i μ (T/4)+3 := by
  cases i <;> simp [simpleCount,Kind.m]

theorem simpleCount_limit (hk : 4 ≤ k) (i : Kind) (hμ : 0 < μ) :
    Tendsto (fun T => (simpleCount k i μ T:ℝ)*T^(gamma k i)) (𝓝[>] 0)
      (𝓝 (i.m*μ*4^(gamma k i))) := by
  have ht : Tendsto (fun T : ℝ => T/4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun _ hT =>
      div_pos hT (by norm_num : (0:ℝ) < 4)⟩
    simpa using (((continuous_id'.div_const (4:ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have ha := ((block_limit hk i hμ).comp ht).const_mul i.m
  have hb := ((ha.mul_const ((4:ℝ)^(gamma k i))).add ((small_gamma hk i).const_mul 3))
  rw [mul_zero,add_zero] at hb
  apply hb.congr'
  filter_upwards [small_pos] with T hT
  rw [simpleCount_eq,add_mul,Function.comp_apply,← mul_assoc i.m, mul_assoc _ ((T/4)^(gamma k i)),
    ← Real.mul_rpow (by positivity) (by norm_num),div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem Data.simple_gain (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) :
    0 < simpleRate k c ν ν₁ β d i ∧
    d*Bstar ν k/2 < d*Bstar ν k-simplePrice c ν ν₁ β i/(simpleRate k c ν ν₁ β d i)^i.power := by
  have hp := D₀.simple_positive i
  have hb := mul_pos D₀.signs.2.2.2.2 (Bstar_pos D₀.signs.2.1.1 k)
  let μ := simpleRate k c ν ν₁ β d i
  have h₀ : 2*simplePrice c ν ν₁ β i/(d*Bstar ν k) < μ := lt_one_add _
  have h₁ : 1 ≤ μ := le_add_of_nonneg_right (div_pos (by positivity) hb).le
  have hμ := zero_lt_one.trans_le h₁
  have h₂ := h₀.trans_le (le_self_pow₀ h₁ (kind_pos i).ne')
  refine ⟨hμ,?_⟩
  rw [lt_sub_comm,div_lt_iff₀ (pow_pos hμ _)]
  linarith only [(div_lt_iff₀ hb).mp h₂]

theorem Data.simple_radius (D₀ : Data g H ψ k c ν ν₁ β d) : 0 < simpleRadius k ν d := by
  have h₀ := D₀.signs.2.2.2.2
  have h₁ := Bstar_pos D₀.signs.2.1.1 k
  unfold simpleRadius
  positivity

end Switching.Two.Paper
