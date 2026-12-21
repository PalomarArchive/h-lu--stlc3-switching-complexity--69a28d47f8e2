module
public import MCSSStatementBase

public import LowSupport

@[expose] public section

/-! Uniform interpolation of slopes and heights. For stationary fields the horizontal velocity multiplies the difference of the slopes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a d : ℝ → ℝ} {k : ℕ} {c : ℝ}

def mix (θ a d : ℝ) := (1-θ)*a + θ*d

lemma mix_le {u v w θ : ℝ} (ht : θ ∈ Icc 0 1) (hu : u ≤ w) (hv : v ≤ w) :
    mix θ u v ≤ w := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hv ht.1]

lemma le_mix {u v w θ : ℝ} (ht : θ ∈ Icc 0 1) (hu : w ≤ u) (hv : w ≤ v) :
    w ≤ mix θ u v := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hv ht.1]

lemma abs_mix {u v θ r : ℝ} (ht : θ ∈ Icc 0 1) (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |mix θ u v| ≤ r :=
  abs_le.mpr ⟨le_mix ht (abs_le.mp hu).1 (abs_le.mp hv).1,
    mix_le ht (abs_le.mp hu).2 (abs_le.mp hv).2⟩

lemma mix_near {u v θ : ℝ} (ht : θ ∈ Icc 0 1) (he : v ≤ u) :
    |mix θ u v-u| ≤ u-v ∧ |mix θ u v-v| ≤ u-v := by
  have h₁ := mix_le ht le_rfl he
  have h₂ := le_mix ht he le_rfl
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma mix_slope {u v θ : ℝ} (ht : θ ∈ Icc 0 1) :
    |mix θ u v-u| ≤ |u-v| := by
  rw [show mix θ u v-u = θ * (v-u) by unfold mix; ring,abs_mul,
    abs_of_nonneg ht.1,abs_sub_comm v u]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

def SafeAt (f : Plane → Plane) (a d : ℝ → ℝ) (H x : ℝ) : Prop :=
  ∀ θ ∈ Icc (0:ℝ) 1, -H*(a x-d x) ≤
    rate f x (mix θ (a x) (d x)) (mix θ (deriv a x) (deriv d x))

lemma moving_active (hf : AnalyticAt ℝ f 0) (ha : Flat a) (hd : Flat d)
    (hg : ∀ᶠ x in 𝓝[>] (0:ℝ), d x ≤ a x)
    (hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ residual f a x ∧ 0 ≤ residual f d x) :
    ∃ H : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), SafeAt f a d H x := by
  obtain ⟨K,hK,r,hr,hl⟩ := rate_lip hf
  refine ⟨K,?_⟩
  filter_upwards [hg,hs,small ha.slope_small,small hd.slope_small,small ha.value_small,
    small hd.value_small,small (closedBall_mem_nhds (0:ℝ) hr)] with x he hu h₁ h₂ hx hy hx' θ ht
  let y := mix θ (a x) (d x)
  have hxr : |x| ≤ r := by simpa using hx'
  have hyr := (abs_mix ht hx hy).trans hxr
  have h₃ := hl _ _ _ _ hxr hyr (hx.trans hxr) h₁
  have h₄ := hl _ _ _ _ hxr hyr (hy.trans hxr) h₂
  have hh := mix_near ht he
  have h₅ : 0 ≤ rate f x (a x) (deriv a x) := hu.1
  have h₆ : 0 ≤ rate f x (d x) (deriv d x) := hu.2
  rw [show rate f x y (mix θ (deriv a x) (deriv d x)) =
    mix θ (rate f x y (deriv a x)) (rate f x y (deriv d x)) by unfold rate mix; ring]
  apply le_mix ht
  · unfold y
    linarith only [(abs_le.mp h₃).1,h₅,mul_le_mul_of_nonneg_left hh.1 hK.le]
  · unfold y
    linarith only [(abs_le.mp h₄).1,h₆,mul_le_mul_of_nonneg_left hh.2 hK.le]

lemma moving_still (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) (hd : Flat d)
    (hg : ∀ᶠ x in 𝓝[>] (0:ℝ), d x ≤ a x)
    (hs : ∃ H > (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), -H*(a x-d x) ≤ residual f a x) :
    ∃ H : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), SafeAt f a d H x := by
  obtain ⟨K,hK,r,hr,hl⟩ := rate_lip hf
  obtain ⟨H,_,hH⟩ := hs
  obtain ⟨M,hM,hm⟩ := bound_eventually (local_lip hf)
  obtain ⟨R,hR,hr'⟩ := nr hm
  obtain ⟨C,_,hc⟩ := slope_control (ha.sub hd).reg (ha.sub hd).zero
    (hg.mono fun _ h => sub_nonneg.mpr h)
  refine ⟨H+K+M*C,?_⟩
  filter_upwards [pos_right,hg,hH,hc,small ha.slope_small,small ha.value_small,
    small hd.value_small,small (gt_mem_nhds hr),small (gt_mem_nhds hR),
    small ha.reg.eventually_analyticAt,small hd.reg.eventually_analyticAt]
    with x hx he hu hc' h₁ hx₁ hx₂ hxr hxR hxa hxd θ ht
  have h₀ := abs_of_pos hx
  rw [h₀] at hx₁ hx₂
  rw [(hxa.differentiableAt.hasDerivAt.sub hxd.differentiableAt.hasDerivAt).deriv,
    Pi.sub_apply] at hc'
  let y := mix θ (a x) (d x)
  let p := mix θ (deriv a x) (deriv d x)
  have hy : |y| ≤ x := abs_mix ht hx₁ hx₂
  have hnorm : ‖(x,y)‖ ≤ x := by simp [Prod.norm_def,h₀,hy]
  have hp : |(f (x,y)).1| ≤ M*x := by
    have hh := (hr' _ (hnorm.trans hxR.le)).trans (mul_le_mul_of_nonneg_left hnorm hM.le)
    rw [hz,sub_zero,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hh
    exact hh.1
  have hdiff : |(f (x,y)).1 * (p-deriv a x)| ≤ M*C*(a x-d x) := by
    rw [abs_mul]
    have h₃ : |p - deriv a x| ≤ |deriv a x - deriv d x| := mix_slope ht
    refine (mul_le_mul hp h₃ (abs_nonneg _) (mul_nonneg hM.le hx.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc' hM.le]
  have h₂ := hl x y (a x) _ (by rw [h₀]; exact hxr.le) (hy.trans hxr.le)
    (hx₁.trans hxr.le) h₁
  have h₃ : |y - a x| ≤ a x - d x := (mix_near ht he).1
  change -H*(a x-d x) ≤ rate f x (a x) (deriv a x) at hu
  change _ ≤ rate f x y p
  rw [show rate f x y p = rate f x y (deriv a x) - (f (x,y)).1*(p-deriv a x)
    by unfold rate; ring]
  linarith only [hu,(abs_le.mp h₂).1,mul_le_mul_of_nonneg_left h₃ hK.le,(abs_le.mp hdiff).2]

theorem Side.uniform [Finite ι] (h : Side V a d) (hV : Regular V) :
    ∀ᶠ H in atTop, ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, SafeAt (V i) a d H x := by
  simp only [eventually_all]
  intro i
  have hs : ∃ H : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), SafeAt (V i) a d H x := by
    by_cases hi : V i 0 = 0
    · exact moving_still (hV i) hi h.left h.right h.gap (h.still i hi)
    exact moving_active (hV i) h.left h.right h.gap (h.active i hi)
  obtain ⟨L,hL⟩ := hs
  filter_upwards [eventually_ge_atTop L] with H hH
  filter_upwards [h.gap,hL] with x hx he θ ht
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hH) (sub_nonneg.mpr hx)).trans (he θ ht)

end Switching.Low

