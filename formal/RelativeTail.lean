module
public import MCSSStatementBase

public import RelativeModel

@[expose] public section

/-! A primitive controls the fourth power of the transverse coordinate
on zero-weight stretches. In the polynomial affine chart these stretches
may contribute to the vertical remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}


theorem along_four : Along F (fun q => q.1*q.2.1^4)
    (fun u q => (act F u q).1*q.2.1^4+q.1*(4*q.2.1^3*(act F u q).2.1)) := by
  refine ⟨by fun_prop,?_⟩
  intro u a b p t ht
  convert (p.dx t ht).mul ((p.dy t ht).fun_pow 4) using 1

theorem fourth_cross (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y^3 ≤ y^4+x^4 := by
  rcases le_total x y with h|h
  · apply (mul_le_mul_of_nonneg_right h (pow_nonneg hy 3)).trans
    rw [← pow_succ']
    exact le_add_of_nonneg_right (by positivity)
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 3) hx).trans
    rw [← pow_succ']
    exact le_add_of_nonneg_left (by positivity)

theorem fourth_error (hM : 0 ≤ M) (hx : M*|x| ≤ 1/16)
    (hy : |y| ≤ 1) (hW : 0 ≤ W) (hd : |d| ≤ M*(|x|+|y|+W)) :
    |x*(4*y^3*d)| ≤ y^4/2+(16*M)^4*|x|^8+W := by
  have h₁ := fourth_cross (show 0 ≤ 16*M*|x|^2 by positivity) (abs_nonneg y)
  rw [mul_pow,← pow_mul,show 2*4=8 by rfl] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ |y|^4)
  have h₃ := mul_le_mul_of_nonneg_right hx (mul_nonneg (pow_nonneg (abs_nonneg y) 3) hW)
  have h₄ := mul_le_mul_of_nonneg_right (show |y|^3 ≤ 1 by exact pow_le_one₀ (abs_nonneg y) hy) hW
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ← Even.pow_abs (by decide : Even 4) y]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (abs_nonneg _)).trans
  linarith only [h₁,h₂,h₃,h₄,hW,show 0 ≤ (16*M)^4*|x|^8 by positivity]

namespace Room
variable (U : Room J)

theorem transverse_rate (hu : PC u) (ha : ‖a‖ ≤ U.d) (hW : |a.2.2| ≤ W) :
    |(act F u a).2.1| ≤ U.L*(|a.1|+|a.2.1|+W) := by
  have h₀ : (act F u 0).2.1 = 0 := by
    simpa using J.horiz u hu 0 (by simpa using J.pos.le)
  have h₁ := (box.mp (U.lip u hu a 0 ha (by simpa using U.pos.le))).2.1
  simp only [Prod.fst_sub,Prod.snd_sub,h₀,sub_zero] at h₁
  have h₂ := (abs_nonneg _).trans hW
  refine h₁.trans (mul_le_mul_of_nonneg_left (box.mpr ?_) U.Lpos.le)
  exact ⟨by linarith only [h₂,abs_nonneg a.2.1],by linarith only [h₂,abs_nonneg a.1],
    by linarith only [hW,abs_nonneg a.1,abs_nonneg a.2.1]⟩

theorem fourth_rate (hu : PC u) (ha : ‖a‖ ≤ U.d) (hx : U.L*|a.1| ≤ 1/16)
    (hW : |a.2.2| ≤ W) :
    (act F u a).1*a.2.1^4+a.1*(4*a.2.1^3*(act F u a).2.1) ≤
    2*(wt u*errSq a)+(16*U.L)^4*highMoment 4 a+W-(1/2)*tail4 4 a := by
  have he := (box.mp (ha.trans U.one)).2.1
  have h₁ := fourth_error U.Lpos.le hx he ((abs_nonneg _).trans hW)
    (U.transverse_rate hu ha hW)
  have h₂ : a.2.1^4 ≤ a.2.1^2 := by
    rw [← Even.pow_abs (by decide : Even 4),← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) he (by decide)
  rw [J.dx u hu a (ha.trans U.data)]
  simp only [errSq,highMoment,tail4,ite_true,show 2*4=8 by rfl]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (wt_mem hu).1
  unfold wt at h₃ ⊢
  linarith only [h₃,(abs_le.mp h₁).2]
end Room

end Switching.Two
