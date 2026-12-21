module
public import MCSSStatementBase

public import SharpCompact

@[expose] public section

/-! An approximate square of the horizontal excursion, in the new clock.
The estimates work across inactive arcs as well as active ones. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem Shape.linear (J : Shape F k) (hH : 0 < H) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ q : State, ‖q‖ ≤ J.r → |q.1| ≤ H*L →
      |q.2.1|+|q.2.2| ≤ H*L^2 → ∀ u, PC u →
      |(act F u q).2.1-lead J u*q.1| ≤ ε*L := by
  have hbc := (J.localB 0 (by simpa using J.pos.le)).1
  let δ := ε/(4*H)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ*(4*H) = ε := div_mul_cancel₀ _ (by positivity)
  have hm := J.Mpos
  filter_upwards [small_pos,near_coeff hbc H hδ,
    small_pow (J.M*H+30*H^2) (show 0 < ε/2 by positivity) (by decide : 1 < 2)]
    with L hL hb hs q hq hx hw u hu
  have hq' := (box.mp hq).1
  have h₁ := (J.localB _ hq').2
  have h₂ := (J.slope q.1 0 hq' (by simpa using J.pos.le)).2
  rw [sub_zero] at h₂
  have h₃ : |J.v 0-u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.2,J.vpos],by linarith [hu.1,J.vlt]⟩
  have h₄ := J.horiz _ hu _ hq
  apply (abs_sub_le _ (q.1*J.B q.1*(J.v q.1-u)) _).trans
  apply (add_le_add (h₄.trans (mul_le_mul_of_nonneg_left hw hm.le)) le_rfl).trans
  rw [show q.1*J.B q.1*(J.v q.1-u)-lead J u*q.1 =
    q.1*J.B q.1*(J.v q.1-J.v 0) + q.1*(J.B q.1-J.B 0)*(J.v 0-u) by unfold lead; ring]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  simp only [abs_mul,abs_of_pos (show 0 < J.B q.1 by linarith [h₁.1])]
  have h₅ : |q.1| *J.B q.1*|J.v q.1-J.v 0| ≤ H*L*3*(10*(H*L)) := by
    have : 0 ≤ J.B q.1 := by linarith [h₁.1]
    gcongr
    · exact h₁.2
    · exact h₂.trans (by gcongr)
  have h₆ : |q.1| *|J.B q.1-J.B 0| *|J.v 0-u| ≤ H*L*δ*2 := by
    gcongr
    exact hb _ hx
  linarith only [hs,h₅,h₆,congrArg (· * L) hδ']

namespace Shape
variable (J : Shape F k)

def scaleY (L : ℝ) (q : State) := (q.2.1+J.c₀*q.1^2)/(J.c₀*L^2)
def rateY (L u : ℝ) (q : State) :=
  ((act F u q).2.1+2*J.c₀*q.1*(act F u q).1)/(J.c₀*L^2)
def scaleQ (L : ℝ) (q : State) := Real.sqrt (J.scaleY L q)
def cover := max J.cap (Real.sqrt (J.cap/J.c₀+J.cap^2))

theorem cover_pos : 0 < J.cover := lt_of_lt_of_le J.cap_pos (le_max_left _ _)

theorem alongY (L : ℝ) : Along F (J.scaleY L) (J.rateY L) := by
  refine ⟨by unfold scaleY; fun_prop,?_⟩
  intro u a b v t ht
  convert ((v.dy t ht).add (((v.dx t ht).fun_pow 2).const_mul J.c₀)).div_const
    (J.c₀*L^2) using 1
  · rfl
  unfold rateY
  norm_num
  ring

theorem contQ (L : ℝ) : Continuous (J.scaleQ L) := (J.alongY L).cont.sqrt

theorem rateY_bound (he : 0 < ε) : ∀ᶠ L in 𝓝[>] 0,
    ∀ q : State, Regime J J.cap L q → ∀ u, PC u →
      L*|J.rateY L u q| ≤ 2*J.ν*wt u*(|q.1|/L)+ε := by
  have hc := J.cpos
  have hcap := J.cap_pos
  have hk := J.order
  filter_upwards [small_pos,J.linear (show 0 < 2*J.cap by positivity)
    (show 0 < ε*J.c₀ by positivity),small_lt one_pos] with L hL h h₁ q hq u hu
  have h₂ : |q.2.1|+|q.2.2| ≤ 2*J.cap*L^2 := by
    linarith only [hq.e,hq.w,mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hL.le h₁.le
      (by omega : 2 ≤ 2*k+1)) hcap.le]
  have h₃ := h q hq.safe (hq.x.trans (by linarith only [mul_pos hcap hL])) h₂ u hu
  have heq : lead J u+2*J.c₀*u = 2*J.c₀*J.ν*wt u := by
    rw [mul_assoc 2 J.c₀ J.ν,J.cν,lead,c₀,p₀,wt,wt]; ring
  rw [rateY,J.dx _ hu _ hq.safe,abs_div,abs_of_pos (show 0 < J.c₀*L^2 by positivity)]
  rw [show (act F u q).2.1+2*J.c₀*q.1*u =
    ((act F u q).2.1-lead J u*q.1)+(2*J.c₀*J.ν*wt u)*q.1 by rw [← heq]; ring]
  have hn := J.νpos
  have hp := (wt_mem hu).1
  apply le_trans (b := L*((ε*J.c₀*L+2*J.c₀*J.ν*wt u*|q.1|)/(J.c₀*L^2)))
  · apply mul_le_mul_of_nonneg_left _ hL.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*J.c₀*J.ν*wt u by positivity)]
    exact add_le_add h₃ le_rfl
  · exact le_of_eq (by field_simp; ring)
end Shape

theorem Regime.Q (hq : Regime J J.cap L a) (hL : 0 < L) :
    J.scaleQ L a ≤ J.cover := by
  apply le_max_of_le_right
  apply Real.sqrt_le_sqrt
  have hc := J.cpos
  have hx := pow_le_pow_left₀ (abs_nonneg _) hq.x 2
  rw [sq_abs,mul_pow] at hx
  unfold Shape.scaleY
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith only [(le_abs_self _).trans hq.e,mul_le_mul_of_nonneg_left hx hc.le]

theorem Regime.X (hq : Regime J J.cap L a) (hL : 0 < L) :
    |a.1|/L ≤ J.cover :=
  le_max_of_le_left ((div_le_iff₀ hL).mpr hq.x)

theorem sqrt_gap (hx : 0 ≤ x) (y : ℝ) : (Real.sqrt y-x)^2 ≤ |y-x^2| := by
  rcases le_total 0 y with h|h
  · rcases le_total (Real.sqrt y) x with h₁|h₁
    · nlinarith only [Real.sq_sqrt h,neg_le_abs (y-x^2),
        mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg y)]
    · nlinarith only [Real.sq_sqrt h,le_abs_self (y-x^2),mul_le_mul_of_nonneg_left h₁ hx]
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    linarith only [h,neg_le_abs (y-x^2)]

theorem Shape.gap (J : Shape F k) (a : State) (hL : 0 < L) :
    (J.scaleQ L a-|a.1|/L)^4 ≤ errSq a/(J.c₀^2*L^4) := by
  have hc := J.cpos
  have h := pow_le_pow_left₀ (sq_nonneg _) (sqrt_gap
    (show 0 ≤ |a.1|/L by positivity) (J.scaleY L a)) 2
  rw [← pow_mul,sq_abs] at h
  apply h.trans
  rw [div_pow,sq_abs]
  unfold scaleY errSq
  exact le_of_eq (by field_simp; ring)

end Switching.Two
