module
public import MCSSStatementBase

public import KawskiMove

@[expose] public section

/-! Two opposite constant inputs produce an excursion of x₁.
The other two horizontal coordinates stay between their endpoint values. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

def up (y B d r : ℝ) (j : ℕ) := y + B*(r/d)^j
def down (y B d r : ℝ) (j : ℕ) := y + 2*B - B*((d-r)/d)^j

lemma rise (ha : 0 < A) (hd : 0 < d) (hb : |b| ≤ A*d) (y z : ℝ) :
    Move A d 0 y z b (y+b*d/2) (z+b^3*d/4)
      (cost (fun r => up y (b*d/2) d r 2) (fun r => up z (b^3*d/4) d r 4) d) := by
  have hu : |b/d| ≤ A := by rwa [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hm := move_of_solution ha hu hd (fun r => b*(r/d))
    (fun r => up y (b*d/2) d r 2) (fun r => up z (b^3*d/4) d r 4)
    (fun r => by
      convert ((hasDerivAt_id' r).div_const d).const_mul b using 1
      ring)
    (fun r => by
      convert HasDerivAt.const_add y
        ((((hasDerivAt_id' r).div_const d).pow 2).const_mul (b*d/2)) using 1
      · rfl
      norm_num
      field_simp)
    (fun r => by
      convert HasDerivAt.const_add z
        ((((hasDerivAt_id' r).div_const d).pow 4).const_mul (b^3*d/4)) using 1
      · rfl
      norm_num
      field_simp)
  simpa [up,div_self hd.ne'] using hm

lemma fall (ha : 0 < A) (hd : 0 < d) (hb : |b| ≤ A*d) (y z : ℝ) :
    Move A d b (y+b*d/2) (z+b^3*d/4) 0 (y+b*d) (z+b^3*d/2)
      (cost (fun r => down y (b*d/2) d r 2) (fun r => down z (b^3*d/4) d r 4) d) := by
  have hu : |-(b/d)| ≤ A := by rwa [abs_neg,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hh (r : ℝ) := ((hasDerivAt_id' r).const_sub d).div_const d
  have hm := move_of_solution ha hu hd (fun r => b*((d-r)/d))
    (fun r => down y (b*d/2) d r 2) (fun r => down z (b^3*d/4) d r 4)
    (fun r => by
      convert (hh r).const_mul b using 1
      ring)
    (fun r => by
      convert (((hh r).pow 2).const_mul (b*d/2)).const_sub (y+2*(b*d/2)) using 1
      · rfl
      norm_num
      field_simp)
    (fun r => by
      convert (((hh r).pow 4).const_mul (b^3*d/4)).const_sub (z+2*(b^3*d/4)) using 1
      · rfl
      norm_num
      field_simp)
  simp only [down,sub_zero,div_self hd.ne',mul_one,one_pow,sub_self,zero_div,
    zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),mul_zero] at hm ⊢
  convert hm using 1 <;> ring

lemma up_down_bound {B r : ℝ} (h₀ : |y| ≤ Y) (h₁ : |y+2*B| ≤ Y)
    (hd : 0 < d) (hr : r ∈ Icc 0 d) (j : ℕ) :
    |up y B d r j| ≤ Y ∧ |down y B d r j| ≤ Y := by
  have hh (q : ℝ) (hq : q ∈ Icc 0 1) :
      |y+B*q| ≤ Y ∧ |y+2*B-B*q| ≤ Y := by
    obtain ⟨a,c⟩ := abs_le.mp h₀
    obtain ⟨e,f⟩ := abs_le.mp h₁
    have hn : 0 ≤ 2-q := by linarith [hq.2]
    rw [abs_le,abs_le]
    constructor
    · constructor
      · linarith [mul_le_mul_of_nonneg_right a hn,mul_le_mul_of_nonneg_right e hq.1]
      linarith [mul_le_mul_of_nonneg_right c hn,mul_le_mul_of_nonneg_right f hq.1]
    constructor
    · linarith [mul_le_mul_of_nonneg_right a hq.1,mul_le_mul_of_nonneg_right e hn]
    linarith [mul_le_mul_of_nonneg_right c hq.1,mul_le_mul_of_nonneg_right f hn]
  have hf (p : ℝ) (hp : 0 ≤ p) (hle : p ≤ d) : (p/d)^j ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ (by positivity) ((div_le_one hd).mpr hle)⟩
  exact ⟨(hh _ (hf r hr.1 hr.2)).1,
    (hh _ (hf _ (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1))).2⟩

theorem triangle (ha : 0 < A) (hd : 0 < d) (hb : |b| ≤ A*d)
    (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hy' : |y+b*d| ≤ Y) (hz' : |z+b^3*d/2| ≤ Z) :
    ∃ w, Move A (2*d) 0 y z 0 (y+b*d) (z+b^3*d/2) w ∧ |w| ≤ 2*d*(Z^2+Y^7) := by
  have h₁ (r : ℝ) := up_down_bound (r := r) (B := b*d/2) hy (by convert hy' using 2; ring) hd (j := 2)
  have h₂ (r : ℝ) := up_down_bound (r := r) (B := b^3*d/4) hz (by convert hz' using 2; ring) hd (j := 4)
  have hm := (rise ha hd hb y z).join (fall ha hd hb y z)
  rw [← two_mul] at hm
  refine ⟨_,hm,(abs_add_le _ _).trans ?_⟩
  rw [mul_assoc,two_mul]
  exact add_le_add (cost_bound hd.le (fun r hr => (h₁ (r := r) hr).1)
      (fun r hr => (h₂ (r := r) hr).1)) (cost_bound hd.le
      (fun r hr => (h₁ (r := r) hr).2) (fun r hr => (h₂ (r := r) hr).2))

end Switching.Access.Kawski
