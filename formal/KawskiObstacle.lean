module
public import MCSSStatementBase

public import KawskiPotential

@[expose] public section

/-! At a fixed bound on sign changes, a sufficiently short path
cannot reach x₄ < 0. Even the condition x₁(T) = 0 can be dropped. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

structure Curve (A T : ℝ) (x y z w : ℝ → ℝ) : Prop where
  ht : 0 ≤ T
  y₀ : y 0 = 0
  w₀ : w 0 = 0
  bound : ∀ t ∈ Icc 0 T, |x t| ≤ A*T
  cy : ContinuousOn y (Icc 0 T)
  cz : ContinuousOn z (Icc 0 T)
  cw : ContinuousOn w (Icc 0 T)
  dy : ∀ t ∈ Ioo 0 T, HasDerivAt y (x t) t
  dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (x t^3) t
  dw : ∀ t ∈ Ioo 0 T, HasDerivAt w (z t^2-y t^7) t

lemma Curve.second (H : Curve A T x y z w) (hv : A*T ≤ 1) (ha : a ∈ Icc 0 T) :
    |y a| ≤ a := by
  have h (t) (ht : t ∈ Ioo 0 a) :=
    abs_le.mp ((H.bound t (Ioo_subset_Icc_self (Ioo_subset_Ioo le_rfl ha.2 ht))).trans hv)
  have hc := H.cy.mono (Icc_subset_Icc le_rfl ha.2)
  have hh (t) (ht : t ∈ Ioo 0 a) := H.dy t (Ioo_subset_Ioo le_rfl ha.2 ht)
  have hp := increasing (f := fun t => t+y t) ha.1 (continuousOn_id.add hc)
    fun t ht => ⟨_,(hasDerivAt_id' t).fun_add (hh t ht),by linarith [(h t ht).1]⟩
  have hn := increasing (f := fun t => t-y t) ha.1 (continuousOn_id.sub hc)
    fun t ht => ⟨_,(hasDerivAt_id' t).fun_sub (hh t ht),by linarith [(h t ht).2]⟩
  rw [H.y₀] at hp hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Curve.front (H : Curve A T x y z w) (hY : ∀ t ∈ Icc 0 T, |y t| ≤ Y) :
    Front T x y z (fun t => w t+Y^7*t) := by
  refine ⟨H.cy,H.cz,H.cw.add (continuousOn_const.mul continuousOn_id),H.dy,H.dz,?_⟩
  intro t ht
  refine ⟨_,(H.dw t ht).fun_add ((hasDerivAt_id' t).const_mul (Y^7)),?_⟩
  have hp : y t^7 ≤ Y^7 := (le_abs_self _).trans (by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hY t (Ioo_subset_Icc_self ht)) 7)
  linarith only [hp]

theorem Curve.obstacle (H : Curve A T x y z w)
    (hT : T ≤ 1) (hA : A*T ≤ 1) (hs : T*(4*(n+2:ℝ))^6 ≤ 1)
    (hx : AtMost x 0 T n) : 0 ≤ w T := by
  obtain ⟨r,hr,hr'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.ht) H.cy.abs
  let Y := |y r|
  have hY : ∀ t ∈ Icc 0 T, |y t| ≤ Y := fun _ ht => hr' ht
  have h₁ := H.front hY
  have he := h₁.mono le_rfl H.ht le_rfl
  rw [H.w₀,mul_zero,add_zero] at he
  by_contra! hw
  have hp : 0 < Y := by
    refine (abs_nonneg _).lt_of_ne (fun hh => ?_)
    change (0:ℝ) = Y at hh
    rw [← hh] at he
    norm_num at he
    exact hw.not_ge he
  let L := 4*(n+2:ℝ)
  have hL : 0 < L := by unfold L; positivity
  let l := Y/L
  have hl : 0 < l := by unfold l; positivity
  have hi : Y ≤ 1 := ((H.second hA hr).trans hr.2).trans hT
  have hh : (w T+Y^7*T)-(w 0+Y^7*0) ≤ l^6 := by
    have h₂ : T*L^6 ≤ 1 := hs
    have h₃ : Y^7*T ≤ l^6 := by
      rw [show l^6 = Y^6/L^6 by unfold l; rw [div_pow],
        le_div_iff₀ (by positivity)]
      calc
        _ = Y^6*(Y*(T*L^6)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((mul_le_of_le_one_right hp.le h₂).trans hi)
    rw [H.w₀,mul_zero,add_zero,sub_zero]
    linarith only [hw,h₃]
  have hm := sum_signs (y := y) le_rfl hr.1 hr.2 (show (1:ℝ)^2 = 1 by norm_num)
    (show 0 ≤ 3*l by positivity) (n := n+1)
    (fun h => hx 1 (by norm_num) (h.extend le_rfl hr.2))
    (fun a b ha hab hb σ hσ hsg => h₁.sign ha hab hb hT hl hh hσ hsg)
  rw [H.y₀,sub_zero] at hm
  push_cast at hm
  have he' : l*L = Y := div_mul_cancel₀ _ hL.ne'
  unfold L at he'
  change Y ≤ _ at hm
  linarith only [he',hm,hp]

end Switching.Access.Kawski
