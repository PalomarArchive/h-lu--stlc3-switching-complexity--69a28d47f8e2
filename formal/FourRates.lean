module
public import MCSSStatementBase

public import FourDual
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! The two dual slopes are also the amplitudes of the optimal sawtooth.
With an odd number of mixed turns, the two other populations differ by
at least one. The larger population receives the smaller slope. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

def den (n : ℝ) := Real.sqrt ((n-1)^2+1)
def low (n : ℝ) := (n-2)/den n
def high (n : ℝ) := n/den n
def effective (n : ℝ) := 1+((n-1)^2-1)/den n
def D (N : ℕ) : ℝ := if Even N then effective N else N

variable {n : ℝ}

theorem den_pos (n : ℝ) : 0 < den n := by unfold den; positivity
theorem den_sq (n : ℝ) : den n ^ 2 = (n-1)^2+1 :=
  Real.sq_sqrt (by positivity)

theorem effective_two : effective 2 = 1 := by norm_num [effective]

theorem effective_ge (hn : 4 ≤ n) : n-1/2 ≤ effective n := by
  have hx : 0 ≤ n-4 := by linarith
  have hs : 0 ≤ (n-1)^2-1 := by nlinarith
  have h : (n-3/2)*den n ≤ (n-1)^2-1 := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (den_pos n).le)
      hs (by decide : 2 ≠ 0)).mp
    rw [mul_pow,den_sq]
    linarith only [pow_nonneg hx 3,sq_nonneg (n-4),hx]
  have hh := (le_div_iff₀ (den_pos _)).mpr h
  unfold effective
  linarith

theorem effective_pos (hn : 4 ≤ n) : 0 < effective n := by
  linarith [effective_ge hn]

theorem rates (hn : 2 < n) :
    0 < low n ∧ low n ≤ high n ∧ (low n)^2+(high n)^2 = 2 := by
  have hd := den_pos n
  unfold low high
  refine ⟨div_pos (by linarith) hd,div_le_div_of_nonneg_right (by linarith) hd.le,?_⟩
  rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),den_sq]
  ring

theorem balance (n : ℝ) :
    n*low n = effective n-1 ∧ (n-2)*high n = effective n-1 := by
  unfold low high effective
  constructor <;> ring

theorem rates_bill (hn : 2 < n) :
    n*(low n)^3 + (n-2)*(high n)^3 = 2*(effective n-1) := by
  obtain ⟨h1,h2⟩ := balance n
  have h3 := (rates hn).2.2
  rw [pow_succ,pow_succ (high n),mul_left_comm n,mul_left_comm (n-2),h1,h2,← add_mul,h3]

theorem rates_sum (hn : 2 < n) : 2 ≤ (low n)^3+(high n)^3 := by
  obtain ⟨hl,hh,he⟩ := rates hn
  have hh' := hl.trans_le hh
  have h1 := mul_nonneg (sq_nonneg (low n-1)) (show 0 ≤ 2*low n+1 by positivity)
  have h2 := mul_nonneg (sq_nonneg (high n-1)) (show 0 ≤ 2*high n+1 by positivity)
  linarith only [h1,h2,he]

theorem bill_le {A B M : ℝ} (hn : 2 < n) (he : A+B+M = n)
    (hm : 1 ≤ M) (ha : B+1 ≤ A) :
    A*(low n)^3+B*(high n)^3+M ≤ effective n := by
  obtain ⟨hl,hh,_⟩ := rates hn
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ hl.le hh 3)
  have h1 := mul_nonneg (sub_nonneg.mpr ha) hd
  have h2 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (rates_sum hn))
  have h3 := congrArg (fun x => x*((low n)^3+(high n)^3)) he
  linarith only [h1,h2,h3,rates_bill hn]

theorem high_bill (hw : 4 ≤ N) (hne : Even N) (hlen : w.length = N)
    (he : d.1.2 ≠ (last d w).1.2) :
    ∃ r s ξ : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r^2 = 1+ξ ∧ s^2 = 1-ξ ∧
      bill r s d w ≤ effective N := by
  have hn : 2 < (N:ℝ) := by exact_mod_cast (by omega : 2 < N)
  obtain ⟨hl,hhl,hs⟩ := rates hn
  have hh := hl.trans_le hhl
  obtain ⟨A,B,M,h1,h2,hb⟩ := billing d w
  rw [hlen] at h1
  rw [ite_eq_right he] at h2
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  rw [even_iff_two_dvd] at hne
  rcases lt_or_gt_of_ne (show A ≠ B by omega) with ha|ha
  · refine ⟨high N,low N,(high N)^2-1,hh.le,hl.le,by ring,by linarith only [hs],?_⟩
    rw [hb,add_comm ((A:ℝ)*_)]
    apply bill_le hn _ hm
    · exact_mod_cast ha
    · exact_mod_cast (by omega : B+A+M=N)
  refine ⟨low N,high N,(low N)^2-1,hl.le,hh.le,by ring,by linarith only [hs],?_⟩
  rw [hb]
  exact bill_le hn (by exact_mod_cast h1) hm (by exact_mod_cast ha)

end Switching.Four
