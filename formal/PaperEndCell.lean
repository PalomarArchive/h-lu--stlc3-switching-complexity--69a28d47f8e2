module
public import MCSSStatementBase

public import PaperTrial

@[expose] public section

/-! Shooting through the reference endpoints with a prescribed active
length. The two outer durations are strictly positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}

variable {V : Room J.comparison}

namespace Prepared
variable (P₀ : Prepared V g ψ r L) (T : Window X ψ g ν C L τ h)
include P₀ T

theorem continuous_residual :
    ContinuousOn (fun α => disparity X ψ (trialY V X ψ τ α) τ h)
      (Icc 0 (retreat X τ h)) := by
  let S := Icc 0 (retreat X τ h)
  have hc (t : ℝ) (ht : t ∈ Icc 0 h) : ContinuousOn (fun α => ψ (riseX X τ α t)) S :=
    fun α ha => ((P₀.curve _ (T.line ha ht)).continuousAt.comp (f := fun a => riseX X τ a t)
      (show ContinuousAt (fun a => riseX X τ a t) α by unfold riseX; fun_prop)).continuousWithinAt
  have hl : ContinuousOn (launch X ψ τ) S := by
    have h₀ : ContinuousOn (fun α => ψ (X τ-α)) S := by
      simpa only [riseX,add_zero] using hc _ (left_mem_Icc.mpr T.run.length.le)
    exact (continuousOn_const.sub continuousOn_id).prodMk
      ((continuousOn_const.sub h₀).prodMk continuousOn_const)
  have hu := V.continuous_run right_pc hl (continuousOn_const (c := h)) fun _ ha =>
    ⟨T.run.length.le,P₀.fits T ha⟩
  exact ((hc h (right_mem_Icc.mpr T.run.length.le)).add hu.snd.fst).sub continuousOn_const

theorem shoot (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
    (hk : 0 < κ) (hc : C*L ≤ (1-ν)/4) (hd : Response.remainder κ B C *L ≤ κ*(1-ν)/8) :
    ∃ α ∈ Ioo 0 (retreat X τ h), disparity X ψ (trialY V X ψ τ α) τ h = 0 := by
  apply zero_inside T.width.1 (P₀.continuous_residual T)
  · exact (P₀.response T (left_mem_Icc.mpr T.width.1.le)).positive T B₀ hr hb hk hd rfl
  exact (P₀.response T (right_mem_Icc.mpr T.width.1.le)).negative T B₀ hr hb hk hc hd rfl
end Prepared

structure EndCell (F : Pair) (X ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (r τ h : ℝ) where
  α : ℝ
  interior : α ∈ Ioo 0 (retreat X τ h)
  Y : ℝ → ℝ
  response : Response X ψ g Y r τ h α
  hit : disparity X ψ Y τ h = 0
  b : State
  first : Leg (scalar F) (-1) (X τ,0,0) (launch X ψ τ α)
  up : Leg (scalar F) 1 (launch X ψ τ α) b
  last : Leg (scalar F) (-1) b (X (τ+h),0,0)
  first_time : first.h = α
  up_time : up.h = h
  last_time : last.h = retreat X τ h-α
  line : ∀ t ∈ Icc 0 h, (up.g t).1 = riseX X τ α t
  transverse : ∀ t ∈ Icc 0 h, (up.g t).2.1 = Y t-ψ (riseX X τ α t)

theorem Prepared.end_cell (P₀ : Prepared V g ψ r L) (T : Window X ψ g ν C L τ h)
    (B₀ : RateBounds g κ B r) (hr : 2*L ≤ r) (hb : B*h ≤ 1/2)
    (hk : 0 < κ) (hc : C*L ≤ (1-ν)/4) (hd : Response.remainder κ B C *L ≤ κ*(1-ν)/8)
    (hf : Fall F ψ R) (hR : 2*L ≤ R) : Nonempty (EndCell F X ψ g r τ h) := by
  obtain ⟨α,ha,he⟩ := P₀.shoot T B₀ hr hb hk hc hd
  have ha' := Ioo_subset_Icc_self ha
  have hh := T.run.length
  have hl : L ≤ R := by linarith only [hR,hh,T.run.short]
  have hx : |X τ-α| ≤ R := by
    simpa [riseX] using (T.line ha' (left_mem_Icc.mpr hh.le)).trans hR
  have hx' := T.run.low.trans hl
  have hy := T.run.high.trans hl
  obtain ⟨p,hp,_⟩ := hf (e₀ := 0) (e₁ := ψ (X τ)-ψ (X τ-α)) hx' hx' hx
    (sub_lt_self _ ha.1) (add_zero _) (by ring)
  let v := V.run 1 (launch X ψ τ α) h
  have hv : v.1 = riseX X τ α h := P₀.horizontal T ha' (right_mem_Icc.mpr hh.le)
  have hv' : |v.1| ≤ R := by rw [hv]; exact (T.line ha' (right_mem_Icc.mpr hh.le)).trans hR
  have ht : v.1-X (τ+h) = retreat X τ h-α := by rw [hv,riseX,retreat]; ring
  have hvh : ψ v.1+v.2.1 = ψ (X (τ+h)) := by rw [hv]; exact sub_eq_zero.mp he
  obtain ⟨q,hq,_⟩ := hf hy hv' hy (sub_pos.mp (ht.symm ▸ sub_pos.mpr ha.2)) hvh (add_zero _)
  refine ⟨α,ha,trialY V X ψ τ α,P₀.response T ha',he,planeProj v,p,dropHeight (P₀.leg T ha'),
    q,by rw [hp,sub_sub_cancel],rfl,hq.trans ht,fun _ ht => P₀.horizontal T ha' ht,?_⟩
  intro t _
  unfold trialY
  rw [add_sub_cancel_left]
  rfl


theorem end_cells (J : Shape F k) (R₀ : Reference X g ψ c ν r₀ K)
    (D₀ : Data g H ψ k c ν ν₁ β d)
    (A₀ : CurveBounds g ψ c ν C R) (B₀ : RateBounds g (2*c*ν) B r)
    (hf : ∃ r, 0 < r ∧ Fall F ψ r) (hp : Horizontal (shadow F) g ψ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {τ h}, Slice L τ h → Nonempty (EndCell F X ψ g r τ h) := by
  obtain ⟨V⟩ := room_exists J.comparison
  obtain ⟨r',hr,hfall⟩ := hf
  have hc := D₀.signs.1
  have hv := D₀.signs.2.1.1
  have hw := sub_pos.mpr D₀.signs.2.1.2
  have hk : 0 < 2*c*ν := by positivity
  filter_upwards [small_lt R₀.radius,small_lt A₀.radius,R₀.arc D₀,
    prepared V A₀ B₀.radius hp,small_mul 2 B₀.radius,small_mul 2 hr,
    small_mul B (by norm_num : (0:ℝ)<1/2),small_mul C (show 0 < (1-ν)/4 by positivity),
    small_mul (Response.remainder (2*c*ν) B C) (show 0 < 2*c*ν*(1-ν)/8 by positivity)]
    with L h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ τ h hs
  exact h₄.end_cell (R₀.window A₀ h₁.le h₂.le h₃ hs) B₀ h₅.le
    ((mul_le_mul_of_nonneg_left hs.short (zero_le_one.trans B₀.constant)).trans h₇.le)
    hk h₈.le h₉.le hfall h₆.le

end Switching.Two.Paper
