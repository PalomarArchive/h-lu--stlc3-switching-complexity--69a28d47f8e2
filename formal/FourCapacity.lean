module
public import MCSSStatementBase

public import FourDeficit

@[expose] public section

/-! At fixed odd s the unmixed groups have maximal effective count
exactly when they differ by one. Equality in the combined bound also
forces a single change in the sign of the second velocity component. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

theorem P_sq (s : ℝ) : (P s)^2 = (s^2-1)^2/(s^2+1) := by
  rw [P,div_pow,Real.sq_sqrt (by positivity)]

theorem optimum (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ |a-b|) :
    capacity a b ≤ P (a+b) ∧ (capacity a b = P (a+b) ↔ |a-b| = 1) := by
  have h₀ := capacity_pos ha hb
  have hs : 1 ≤ (a-b)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd 2
  have ht : 0 < (a+b)^2-(a-b)^2 := by nlinarith
  have h₁ : 0 < (a+b)^2-1 := by linarith
  have h₂ : 0 < P (a+b) := by rw [P]; positivity
  rcases hd.eq_or_lt with he|he
  · have h₃ : (a-b)^2 = 1 := by rw [← sq_abs,← he]; norm_num
    have h₄ : capacity a b = P (a+b) :=
      (pow_left_inj₀ h₀.le h₂.le (by decide : 2 ≠ 0)).mp
        (by rw [capacity_alt ha hb,h₃,P_sq])
    exact ⟨h₄.le,iff_of_true h₄ he.symm⟩
  have h₃ : 1 < (a-b)^2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ he (by norm_num) (by decide : 2 ≠ 0)
  have h₄ : capacity a b < P (a+b) := by
    apply (pow_lt_pow_iff_left₀ h₀.le h₂.le (by decide : 2 ≠ 0)).mp
    rw [capacity_alt ha hb,P_sq]
    refine lt_of_lt_of_le (div_lt_div_of_pos_right
      (pow_lt_pow_left₀ (show (a+b)^2-(a-b)^2 < (a+b)^2-1 by linarith)
        ht.le (by decide : 2 ≠ 0)) (by positivity)) ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact ⟨h₄.le,iff_of_false h₄.ne he.ne'⟩

theorem groups (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ |a-b|) (hm : 1 ≤ m)
    (he : a+b+m = n) :
    m+capacity a b ≤ effective n ∧
    (m+capacity a b = effective n ↔ m = 1 ∧ |a-b| = 1) := by
  have h₁ : 1 ≤ a+b := hd.trans (by
    rw [abs_le]; constructor <;> linarith)
  have h₂ : a+b ≤ n-1 := by linarith
  have h₃ := decreasing.antitoneOn (show a+b ∈ Ici (1:ℝ) from h₁)
    (show n-1 ∈ Ici (1:ℝ) from h₁.trans h₂) h₂
  have h₄ : effective n = n-gap (n-1) := by unfold effective den gap P; ring
  have h₅ : capacity a b ≤ (a+b)-gap (a+b) := by
    rw [gap,sub_sub_cancel]
    exact (optimum ha hb hd).1
  refine ⟨by linarith,?_⟩
  constructor
  · intro h
    have h₆ : gap (n-1) = gap (a+b) := by linarith
    have h₇ := decreasing.injOn (show n-1 ∈ Ici (1:ℝ) from h₁.trans h₂)
      (show a+b ∈ Ici (1:ℝ) from h₁) h₆
    refine ⟨by linarith,(optimum ha hb hd).2.mp ?_⟩
    rw [h₇,gap] at h₄
    linarith
  · rintro ⟨rfl,h⟩
    rw [(optimum ha hb hd).2.mpr h,h₄,show n-1 = a+b by linarith,gap]
    linarith

end Groups

end Switching.Four
