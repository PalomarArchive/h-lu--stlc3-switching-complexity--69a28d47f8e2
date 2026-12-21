module
public import MCSSStatementBase

public import FourRates
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Appendix A, monotonicity of the deficit and its strict half-unit
bound. This also yields strict comparison of all odd and even budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def P (s : ℝ) := (s^2-1)/Real.sqrt (s^2+1)
def gap (s : ℝ) := s-P s

theorem slope (s : ℝ) :
    HasDerivAt gap (1-s*(s^2+3)/(Real.sqrt (s^2+1))^3) s := by
  have h := hasDerivAt_id' s
  have hs := h.pow 2
  have ht := Real.sqrt_pos.mpr (by positivity : 0 < s^2+1)
  have hd := (hs.add_const 1).sqrt (by dsimp; positivity)
  have h₁ := h.sub ((hs.sub_const 1).div hd ht.ne')
  convert h₁ using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one]
  field_simp
  have he := Real.sq_sqrt (by positivity : 0 ≤ s^2+1)
  linarith only [congrArg (fun z => s*z) he]

theorem decreasing : StrictAntiOn gap (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1:ℝ))
    (fun x _ => (slope x).continuousAt.continuousWithinAt)
  intro s hs
  have h₀ : 1 ≤ s := interior_subset hs
  have hp : 0 < s := by linarith
  have hd := Real.sqrt_pos.mpr (by positivity : 0 < s^2+1)
  rw [(slope s).deriv,sub_neg,lt_div_iff₀ (by positivity),one_mul]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,show 3*2 = 2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  have h₁ : 1 ≤ s^2 := one_le_pow₀ h₀
  linarith only [h₁,pow_nonneg hp.le 4]

theorem half (hs : 3 ≤ s) : gap s < 1/2 := by
  apply (decreasing.antitoneOn (show 3 ∈ Ici (1:ℝ) by norm_num)
    (show s ∈ Ici (1:ℝ) from le_trans (by norm_num) hs) hs).trans_lt
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3^2+1)
  have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3^2+1)
  rw [gap,P,sub_lt_comm,lt_div_iff₀ hp]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,h₁]
  norm_num

theorem strict (hn : 4 ≤ n) : n-1/2 < effective n := by
  have h := half (show 3 ≤ n-1 by linarith)
  unfold gap P at h
  unfold effective den
  linarith


theorem gap_pos (hs : 1 ≤ s) : 0 < gap s := by
  have hp : 0 < s := by linarith
  have ht : 0 ≤ s^2-1 := sub_nonneg.mpr (one_le_pow₀ hs)
  rw [gap,sub_pos,P,div_lt_iff₀ (by positivity)]
  apply (pow_lt_pow_iff_left₀ ht (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith

theorem strict_range (hn : 4 ≤ n) : n-1/2 < effective n ∧ effective n < n := by
  have hs := gap_pos (show 1 ≤ n-1 by linarith)
  unfold gap P at hs
  refine ⟨strict hn,?_⟩
  unfold effective den
  linarith

theorem strict_budgets : StrictMonoOn D (Ici 2) := by
  intro i hi j hj hij
  have hi' : 2 ≤ i := hi
  have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have h₁ : D i ≤ i := by
    by_cases h : i = 2
    · subst i; norm_num [D,effective_two]
    rw [D]
    split
    · next h' =>
      obtain ⟨m,hm⟩ := h'
      exact (strict_range (by exact_mod_cast (by omega : 4 ≤ i))).2.le
    · exact le_rfl
  conv_rhs => rw [D]
  split
  · next h' =>
    obtain ⟨m,hm⟩ := h'
    have h₂ := strict (show 4 ≤ (j:ℝ) by exact_mod_cast (by omega : 4 ≤ j))
    linarith
  linarith

def capacity (a b : ℝ) := Real.sqrt (8*a^2*b^2/(a^2+b^2))

theorem capacity_pos (ha : 0 < a) (hb : 0 < b) : 0 < capacity a b := by
  unfold capacity; positivity

theorem capacity_sq (ha : 0 < a) (hb : 0 < b) :
    capacity a b ^ 2 = 8*a^2*b^2/(a^2+b^2) := Real.sq_sqrt (by positivity)

theorem capacity_exact (ha : 0 < a) (hb : 0 < b) :
    capacity a b = Real.sqrt (8/((a^2)⁻¹+(b^2)⁻¹)) := by
  unfold capacity
  congr 1
  field_simp
  ring

theorem capacity_alt (ha : 0 < a) (hb : 0 < b) :
    capacity a b ^ 2 = ((a+b)^2-(a-b)^2)^2 / ((a+b)^2+(a-b)^2) := by
  rw [capacity_sq ha hb,
    show (a+b)^2-(a-b)^2 = 4*a*b by ring,
    show (a+b)^2+(a-b)^2 = 2*(a^2+b^2) by ring]
  field_simp
  ring

end Groups

end Switching.Four
