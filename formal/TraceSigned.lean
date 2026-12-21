module
public import MCSSStatementBase

public import TraceLimit

@[expose] public section

/-! The sign lost by taking the square root of the scaled transverse
coordinate is negligible, uniformly on the whole active trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}
variable {C : Alphabet} {a₀ b₀ c₀ q q' : State} {u s t : ℝ}


def belowZero (x : ℝ) := (min x 0)^3

theorem belowZero_diff (x : ℝ) : HasDerivAt belowZero (3*(min x 0)^2) x := by
  have h : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
    simpa using (hasDerivAt_id' x).fun_pow 3
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [min_eq_left hx.le]
    exact h.congr_of_eventuallyEq ((gt_mem_nhds hx).mono fun y hy => by
      simp [belowZero,min_eq_left (le_of_lt hy)])
  · norm_num at h ⊢
    have hl : HasDerivWithinAt belowZero 0 (Iic 0) 0 :=
      h.hasDerivWithinAt.congr (fun y hy => by simp [belowZero,min_eq_left (mem_Iic.mp hy)])
        (by simp [belowZero])
    have hr : HasDerivWithinAt belowZero 0 (Ici 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp [belowZero,min_eq_right (mem_Ici.mp hy)]) (by simp [belowZero])
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hl.union hr)
  · rw [min_eq_right hx.le]
    norm_num
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => by
      simp [belowZero,min_eq_right (le_of_lt hy)])

theorem Shape.neg_scale (J : Shape F k) (hL : 0 < L) (q : State) :
    |min (J.scaleY L q) 0| ≤ |q.2.1|/(J.c₀*L^2) := by
  have hc := J.cpos
  rw [abs_of_nonpos (min_le_right _ _),neg_le,← neg_div]
  apply le_min
  · exact div_le_div_of_nonneg_right
      ((neg_abs_le _).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · rw [neg_div]
    exact neg_nonpos.mpr (by positivity)

theorem Shape.below_rate (J : Shape F k) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ q : State, Regime J J.cap L q → ∀ u, PC u →
      |L*(3*(min (J.scaleY L q) 0)^2*J.rateY L u q)| ≤
        0*wt u+ε+6*J.ν*J.cover/(J.c₀^2*L^4)*(wt u*errSq q) := by
  have hc := J.cpos
  have hv := J.νpos
  have hcap := J.cap_pos
  have hcov := J.cover_pos
  let δ := ε/(3*(J.cap/J.c₀)^2)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [small_pos,J.rateY_bound hd] with L hL h q hq u hu
  have hp := (wt_mem hu).1
  have hs := J.neg_scale hL q
  have hs' : |min (J.scaleY L q) 0| ≤ J.cap/J.c₀ := hs.trans (by
    rw [div_le_div_iff₀ (by positivity) hc]
    linarith only [mul_le_mul_of_nonneg_right hq.e hc.le])
  rw [abs_mul,abs_mul,abs_of_pos hL,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3*(min (J.scaleY L q) 0)^2),
    mul_left_comm,← sq_abs (min (J.scaleY L q) 0),zero_mul,zero_add]
  apply (mul_le_mul_of_nonneg_left (h _ hq u hu) (by positivity)).trans
  rw [mul_add,add_comm]
  apply add_le_add
  · have : 3*(J.cap/J.c₀)^2*δ = ε := mul_div_cancel₀ _ (by positivity)
    rw [← this]
    gcongr
  · apply le_trans (b := 3*(|q.2.1|/(J.c₀*L^2))^2*(2*J.ν*wt u*J.cover))
    · gcongr
      exact hq.X hL
    rw [div_pow,sq_abs,errSq]
    exact le_of_eq (by ring)

theorem Shape.trace_negative (J : Shape F k) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → ∀ {s q}, w.Trace s q → |min (J.scaleY L q) 0| ≤ ε := by
  have hc := J.cpos
  have hv := J.νpos
  have hcap := J.cap_pos
  have hcov := J.cover_pos
  have hk := J.order
  let M := 6*J.ν*J.cover
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [J.below_rate (show 0 < ε^3/4 by positivity),
    small_pow (M*J.cap) (show 0 < ε^3/2*J.c₀^2 by positivity)
      (show 5 < 2*k+1 by omega)] with L h hpow C z w hw s q hs
  have hL := hw.pos
  have hK : 0 ≤ M/(J.c₀^2*L^4) := by positivity
  have h₁ := ((J.alongY L).comp belowZero_diff).const_mul L
  have h₂ := h₁.trace (ν := 0) hw.pc (hw.tube.imp (fun a ha u hu => h a ha u (hw.pc hu)))
    (show 0 ≤ ε^3/4 by positivity) hK hs w.initial
  have h₃ : M/(J.c₀^2*L^4)*w.energy ≤ ε^3/2*L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hpow,mul_le_mul_of_nonneg_left hw.energy hM.le]
  have h₄ : belowZero (J.scaleY L 0) = 0 := by simp [belowZero,scaleY]
  rw [hw.time,h₄,mul_zero,sub_zero,abs_mul,abs_of_pos hL,belowZero,abs_pow,zero_mul] at h₂
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) he.le (by decide : (3:ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_left _ hL
  linarith only [h₂,h₃]

namespace NegativeWords
def Signed (S : NegativeWords F i) (J : Shape F k) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {s q}, (S.trip n).Trace s q →
    |J.scaleY (S.L n) q-(g (s/S.L n))^2| ≤ ε

theorem Approximates.signed (h : S.Approximates J Q) (hg : Curve J.ν Q) : S.Signed J Q := by
  intro ε he
  have hcov := J.cover_pos
  have hd : 0 < J.cover+1 := by positivity
  filter_upwards [S.descents J,S.small.eventually (J.trace_negative (half_pos he)),
    h _ (div_pos (half_pos he) hd)] with n hw h₁ h₂ s q hs
  have hi := hs.mem hw.pc
  rw [hw.clock] at hi
  have hm : s/S.L n ∈ Domain :=
    ⟨div_nonneg hi.1 hw.pos.le,(div_le_one hw.pos).mpr hi.2⟩
  have hq := hs.on hw.tube
  let x := J.scaleQ (S.L n) q
  let y := Q (s/S.L n)
  have h₃ : |J.scaleY (S.L n) q-x^2| ≤ ε/2 := by
    unfold x Shape.scaleQ
    rw [Real.sq_sqrt',show ∀ z : ℝ, z-max z 0 = min z 0 from fun z => by linarith [min_add_max z 0]]
    exact h₁ hw hs
  have h₄ : |x^2-y^2| ≤ ε/2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (show 0 ≤ x from Real.sqrt_nonneg _) (hg.range hm).1),mul_comm]
    exact (mul_le_mul (h₂ hs) (add_le_add (hq.Q hw.pos) (hg.range hm).2)
      (add_nonneg (Real.sqrt_nonneg _) (hg.range hm).1) (by positivity)).trans
      (div_mul_cancel₀ (ε/2) hd.ne').le
  exact (abs_sub_le _ (x^2) _).trans ((add_le_add h₃ h₄).trans (add_halves _).le)

end NegativeWords

end Switching.Two
