module
public import MCSSStatementBase

public import KawskiTriangle

@[expose] public section

/-! Cancel the cubic increment on each pair of excursions.
Repeating these pairs keeps x₃ uniformly small even while x₂ grows. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

def level (b d : ℝ) (k : ℕ) := 6*k*b*d
def peak (b d : ℝ) := 4*|b|^3*d
def rate (b d : ℝ) (n : ℕ) := (peak b d)^2 + (3*level |b| d n)^7

lemma level_succ (b d : ℝ) (k : ℕ) :
    level b d (k+1) = level b d k + 6*b*d := by
  unfold level
  push_cast
  ring

lemma level_mono {k n : ℕ} (hd : 0 < d) (hkn : k ≤ n) (b : ℝ) :
    |level b d k| ≤ level |b| d n := by
  unfold level
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6),
    abs_of_nonneg (Nat.cast_nonneg k),abs_of_pos hd]
  gcongr

theorem cell {n : ℕ} (ha : 0 < A) (hd : 0 < d) (hb : 2*|b| ≤ A*d)
    (hn : 1 ≤ n) (hy : |y| ≤ level |b| d n) :
    ∃ w, Move A (18*d) 0 y 0 0 (y+6*b*d) 0 w ∧ |w| ≤ 18*d*rate b d n := by
  have hk : 6*|b| * d ≤ level |b| d n := by
    simpa [level,abs_mul,abs_of_pos hd] using level_mono hd hn b
  have hp : 0 < 8*d := by positivity
  have hb' : |b| ≤ A*(8*d) := by nlinarith [abs_nonneg b]
  have hb'' : |-2*b| ≤ A*d := by simpa [abs_mul] using hb
  have hz : |(0:ℝ)| ≤ peak b d := by rw [abs_zero]; unfold peak; positivity
  have hz' : |0 + b^3*(8*d)/2| ≤ peak b d := by
    rw [show 0+b^3*(8*d)/2 = 4*b^3*d by ring]
    simp [peak,abs_mul,abs_pow,abs_of_pos hd]
  have hh : |y+b*(8*d)| ≤ 3*level |b| d n := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hp]
    linarith only [hy,hk,abs_nonneg y,mul_nonneg (abs_nonneg b) hd.le]
  have hu : |y+6*b*d| ≤ 3*level |b| d n := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [hy,hk,abs_nonneg y]
  obtain ⟨v,hv,hv'⟩ := triangle (y := y) ha hp hb' (by linarith [abs_nonneg y]) hz hh hz'
  have h₁ : y+b*(8*d)+(-2*b)*d = y+6*b*d := by ring
  have h₂ : 0+b^3*(8*d)/2+(-2*b)^3*d/2 = 0 := by ring
  obtain ⟨u,hu,hu'⟩ := triangle ha hd hb'' hh hz' (by rwa [h₁]) (by rwa [h₂])
  rw [h₁,h₂] at hu
  have hm := hv.join hu
  rw [show 2*(8*d)+2*d = 18*d by ring] at hm
  refine ⟨_,hm,(abs_add_le _ _).trans ?_⟩
  unfold rate
  linarith only [hv',hu']

theorem climb {k n : ℕ} (ha : 0 < A) (hd : 0 < d) (hb : 2*|b| ≤ A*d)
    (hkn : k ≤ n) :
    ∃ v w, Move A (18*k*d) 0 0 0 0 (level b d k) 0 v ∧
      Move A (18*k*d) 0 (level b d k) 0 0 0 0 w ∧
      |v| ≤ 18*k*d*rate b d n ∧ |w| ≤ 18*k*d*rate b d n := by
  induction k with
  | zero =>
    refine ⟨0,0,?_⟩
    simp [level,Move.stay]
  | succ k ih =>
    obtain ⟨v,w,hv,hw,hv',hw'⟩ := ih (by omega)
    have hn : 1 ≤ n := by omega
    obtain ⟨u,hu,hu'⟩ := cell ha hd hb hn (level_mono hd (show k ≤ n by omega) b)
    obtain ⟨r,hr,hr'⟩ := cell (y := level b d (k+1)) (b := -b) ha hd (by rwa [abs_neg]) hn
      (by rw [abs_neg]; exact level_mono hd hkn b)
    have h₁ := hv.join hu
    rw [← level_succ,show 18*k*d+18*d = 18*↑(k+1)*d by push_cast; ring] at h₁
    rw [show level b d (k+1)+6*(-b)*d = level b d k by rw [level_succ]; ring] at hr
    have h₂ := hr.join hw
    rw [show 18*d+18*k*d = 18*↑(k+1)*d by push_cast; ring] at h₂
    rw [show rate (-b) d n = rate b d n by simp [rate,peak]] at hr'
    refine ⟨_,_,h₁,h₂,(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩ <;>
      push_cast <;> linarith only [hv',hw',hu',hr']

end Switching.Access.Kawski
