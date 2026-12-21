module
public import MCSSStatementBase

public import AttainFlow

@[expose] public section

/-! Mesh parameters and one-sided horizontal cells. For both alphabets
the scale d^a is comparable to R^(k-1), where d is the horizontal step. -/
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


namespace Kind
def degree : Kind → ℕ
  | .ends => 1
  | .interval => 2
theorem degree_pos (i : Kind) : 0 < i.degree := by cases i <;> decide
theorem degree_le (i : Kind) : i.degree ≤ 2 := by cases i <;> decide
theorem degree_power (i : Kind) : i.degree*2 = i.power := by cases i <;> decide
theorem degree_scale (i : Kind) (hk : 4 ≤ k) :
    (1+gamma k i)*(i.degree:ℝ) = ((k-1:ℕ):ℝ) := by
  rw [Nat.cast_sub (by omega)]
  cases i
  · rw [gamma_ends hk]; norm_num [degree]; ring
  · rw [gamma_pc hk]; norm_num [degree]; ring
end Kind

structure Grid (i : Kind) (k : ℕ) (H R d : ℝ) : Prop where
  pos : 0 < d
  small : d^i.degree ≤ H*R^(k-1)
  large : R^(k-1) ≤ H*d^i.degree

namespace Grid

theorem tiny (i : Kind) (hk : 4 ≤ k) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ}, Grid i k H R d → d ≤ ε*R := by
  filter_upwards [small_pos,small_pow H (pow_pos he i.degree)
    (by have := i.degree_le; omega : i.degree < k-1)] with R hR h d hg
  exact (pow_le_pow_iff_left₀ hg.pos.le (by positivity) i.degree_pos.ne').mp
    (by rw [mul_pow]; exact hg.small.trans h)

theorem high (i : Kind) (hk : 4 ≤ k) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ}, Grid i k H R d → R^(2*k) ≤ ε*d^2 := by
  filter_upwards [small_pos,small_lt one_pos,tiny i hk H one_pos,
    small_pow (H^2) he (by omega : (k-1)*2 < 2*k)] with R hR hr hh hp d hg
  have hd := hg.pos
  have hd₁ : d ≤ 1 := by linarith only [hh hg,hr]
  have h₁ := pow_le_pow_left₀ (by positivity) hg.large 2
  rw [mul_pow,← pow_mul,← pow_mul] at h₁
  have h₂ := pow_le_pow_of_le_one hd.le hd₁ (by have := i.degree_pos; omega : 2 ≤ i.degree*2)
  have hh₀ : 0 < H := pos_of_mul_pos_left ((pow_pos hR (k-1)).trans_le hg.large)
    (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hh₀ 2)
  linarith only [hp,mul_le_mul_of_nonneg_left h₁ he.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos he (pow_pos hh₀ 2)).le]

theorem cost (hg : Grid i k H R d) (hk : 4 ≤ k) :
    R^2*d^i.power ≤ H^2*R^(2*k) := by
  have h₁ := pow_le_pow_left₀ (pow_pos hg.pos i.degree).le hg.small 2
  rw [mul_pow,← pow_mul,i.degree_power,← pow_mul] at h₁
  rw [show 2*k = 2+(k-1)*2 by omega,pow_add R]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg R)]

theorem spread (hg : Grid i k H R d) (hk : 4 ≤ k) (hR : 0 < R) :
    R*d^i.degree ≤ H*R^k := by
  have h₁ := mul_le_mul_of_nonneg_left hg.small hR.le
  conv_rhs => rw [show k = (k-1)+1 by omega,pow_succ]
  linarith only [h₁]
end Grid

def extent (x d : ℝ) := max |x| |x+d|
structure Cell (R d x : ℝ) : Prop where
  step : 0 < d
  low : |x| ≤ R
  high : |x+d| ≤ R
  side : x+d ≤ 0 ∨ 0 ≤ x

namespace Cell
variable (hC : Cell R d x)
include hC
theorem radius : extent x d ≤ R := max_le hC.low hC.high
theorem span : d ≤ extent x d := by
  rcases hC.side with h'|h'
  · exact le_max_of_le_left (by linarith only [h',neg_le_abs x])
  · exact le_max_of_le_right (by linarith only [h',le_abs_self (x+d)])
theorem width : d ≤ R := hC.span.trans hC.radius
theorem positive : 0 < extent x d := hC.step.trans_le hC.span
theorem sign : ∃ σ : ℝ, |σ| = 1 ∧
    extent x d/2 ≤ σ*(x+d/2) ∧ ∀ y ∈ Icc x (x+d), 0 ≤ σ*y := by
  have hd := hC.step
  rcases hC.side with h'|h'
  · refine ⟨-1,by norm_num,?_,fun _ hy => by linarith [hy.2]⟩
    rw [extent,abs_of_nonpos (by linarith : x ≤ 0),abs_of_nonpos h',max_eq_left (by linarith)]
    linarith
  · refine ⟨1,by norm_num,?_,fun _ hy => by linarith [hy.1]⟩
    rw [extent,abs_of_nonneg h',abs_of_pos (by linarith : 0 < x+d),max_eq_right (by linarith)]
    linarith
end Cell

structure Trial (i : Kind) (k : ℕ) (H B R d : ℝ) (a : State) : Prop where
  grid : Grid i k H R d
  cell : Cell R d a.1
  e : |a.2.1| ≤ B*extent a.1 d*d^i.degree
  w : |a.2.2| ≤ R^(2*k)

theorem Trial.fits (U : Room J) (i : Kind) (H : ℝ) (hB : 0 < B) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ} {a : State}, Trial i k H B R d a → U.Fits a (8*d) := by
  have hk := J.order
  have hU := U.Lpos
  filter_upwards [small_pos,small_lt one_pos,small_mul (1+8*U.L) U.pos,
    small_pow (B*H) one_pos (by omega : 1 < k)] with R hR h₁ h₂ h₃ d a ha
  have hd := ha.grid.pos
  have hx : ‖a‖ ≤ R := by
    rw [box]
    refine ⟨ha.cell.low,ha.e.trans ?_,ha.w.trans ?_⟩
    · apply le_trans (b := B*R*d^i.degree) (by gcongr; exact ha.cell.radius)
      linarith only [mul_le_mul_of_nonneg_left (ha.grid.spread hk hR) hB.le,h₃]
    · simpa using pow_le_pow_of_le_one hR.le h₁.le (by omega : 1 ≤ 2*k)
  unfold Room.Fits
  linarith only [hx,h₂,mul_le_mul_of_nonneg_left ha.cell.width hU.le]

end Switching.Two
