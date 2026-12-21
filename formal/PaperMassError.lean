module
public import MCSSStatementBase

public import PaperMass

@[expose] public section

/-! Explicit uniform O(1/q) relative error for rounded equal-mass
grids. The constants are independent of the joining time in [1/4,3/4]. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f : ℝ → ℝ} {w : ℕ → ℝ} {a b x y s L K m : ℝ} {n j q : ℕ}


def quality (m k : ℝ) := k*((8/m)/m)^2+8/m

theorem rounding_bound {q n D : ℝ} (hm : 0 < m) (hD : m/4 ≤ D)
    (hq : 8 ≤ q*m) (he : |n-q*D| ≤ 1) :
    0 < q ∧ 0 < n ∧ q ≤ (8/m)*n := by
  have hp : 0 < q := pos_of_mul_pos_left (by linarith : 0 < q*m) hm.le
  have hl : q*m ≤ 8*n := by
    linarith only [hq,mul_le_mul_of_nonneg_left hD hp.le,(abs_le.mp he).1]
  refine ⟨hp,by linarith,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  exact hl

theorem mass_error {q n D h z b : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hD : D ∈ Icc (m/4) 1) (hq : 8 ≤ q*m) (he : |n-q*D| ≤ 1)
    (hh : 0 ≤ h) (hz : m ≤ z) (hint : D/n = z*h) (hb : |b-z| ≤ K*h) :
    q*h ≤ (8/m)/m ∧ |q*h*b-1| ≤ quality m K/q := by
  obtain ⟨hp,hn,hl⟩ := rounding_bound hm hD.1 hq he
  have h₀ : q/n ≤ 8/m := (div_le_iff₀ hn).mpr hl
  have h₁ : q*h ≤ (8/m)/m := by
    rw [le_div_iff₀ hm]
    calc
      _ ≤ q*h*z := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = q/n*D := by rw [show q*h*z = q*(z*h) by ring,← hint]; ring
      _ ≤ q/n := mul_le_of_le_one_right (by positivity) hD.2
      _ ≤ _ := h₀
  refine ⟨h₁,?_⟩
  rw [le_div_iff₀ hp]
  have h₂ : |q*h*z-1| *q ≤ 8/m := by
    rw [show q*h*z-1 = (q*D-n)/n by
      rw [show q*h*z = q*(z*h) by ring,← hint]
      field_simp,abs_div,abs_of_pos hn,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hn.le) hp.le).trans
      (by rw [div_mul_eq_mul_div,one_mul]; exact h₀)
  have h₃ : |q*h*b-q*h*z| *q ≤ K*((8/m)/m)^2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hp.le hh)]
    calc
      _ ≤ q*h*(K*h)*q := by gcongr
      _ = K*(q*h)^2 := by ring
      _ ≤ _ := by gcongr
  exact (mul_le_mul_of_nonneg_right (abs_sub_le _ (q*h*z) 1) hp.le).trans
    (by rw [add_mul]; exact add_le_add h₃ h₂)


def Regular (f : ℝ → ℝ) (K : ℝ) (q n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ j, j < n → ∀ t ∈ Icc (w j) (w (j+1)),
    |q*(w (j+1)-w j)*f t-1| ≤ K/q

theorem arc_mass (hf : Density f) (hm : 0 < m) (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hw : 1/4 ≤ b-a) :
    mass f b-mass f a ∈ Icc (m/4) 1 := by
  have hab : a < b := by linarith
  obtain ⟨t,ht,he⟩ := mass_mean hf ha hb hab
  constructor
  · rw [he]
    have h₁ := hl t ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
    linarith only [mul_le_mul h₁ hw (by norm_num) (hm.le.trans h₁)]
  have h₁ := (mass_mono hf).monotoneOn (show 0 ∈ Icc (0:ℝ) 1 by simp)
    ⟨ha,hab.le.trans hb⟩ ha
  have h₂ := (mass_mono hf).monotoneOn ⟨ha.trans hab.le,hb⟩
    (show 1 ∈ Icc (0:ℝ) 1 by simp) hb
  rw [mass_zero] at h₁
  rw [mass_one hf] at h₂
  linarith

theorem Grid.regular {k : ℝ≥0} (G : Grid f a b n w) (hf : Density f)
    (hk : LipschitzOnWith k f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hw : 1/4 ≤ b-a)
    (hq : 8 ≤ q*m) (he : |(n:ℝ)-q*(mass f b-mass f a)| ≤ 1) :
    Regular f (quality m k) q n w := by
  intro j hj t ht
  have ha := G.lower.trans (G.in_arc j hj.le).1
  have hb := (G.in_arc _ hj).2.trans G.upper
  have hw' := G.ordered j hj
  obtain ⟨z,hz,hz'⟩ := mass_mean hf ha hb hw'
  have hz₀ := Icc_subset_Icc ha hb (Ioo_subset_Icc_self hz)
  have hd := hk.norm_sub_le (Icc_subset_Icc ha hb ht) hz₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hd
  have hz₁ := hd.trans (mul_le_mul_of_nonneg_left
    (show |t-z| ≤ w (j+1)-w j by
      rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hz.1,hz.2]) (by positivity))
  have hi := (G.equal_mass j hj).symm.trans hz'
  exact (mass_error hm k.coe_nonneg (arc_mass hf hm hl G.lower G.upper hw)
    hq he (sub_nonneg.mpr hw'.le) (hl z hz₀) hi hz₁).2

end Switching.Two.Paper
