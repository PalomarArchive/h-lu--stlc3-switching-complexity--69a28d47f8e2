module
public import MCSSStatementBase

public import PaperDrift

@[expose] public section

/-! The single scalar flow giving both reference arcs in §3.
The signed parameter of this auxiliary solution is never a physical
duration. The estimates use the mean value theorem on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
variable {v X Y : ℝ → ℝ} {r K L s t : ℝ}


theorem secant (hx : X 0 = 0) (ht : |t| ≤ r)
    (hd : ∀ z, |z| ≤ r → HasDerivAt X (v z) z) :
    ∃ z : ℝ, |z| ≤ |t| ∧ X t = v z*t := by
  have h (a b : ℝ) (hab : a < b) (hh : ∀ z ∈ Icc a b, |z| ≤ |t|) :
      ∃ z ∈ Ioo a b, X b-X a = v z*(b-a) :=
    mvt hab (fun z hz => (hd z ((hh z hz).trans ht)).continuousAt.continuousWithinAt)
      (fun z hz => hd z ((hh z (Ioo_subset_Icc_self hz)).trans ht))
  rcases lt_trichotomy t 0 with hl|hz|hr
  · have hh : ∀ z ∈ Icc t 0, |z| ≤ |t| := by
      intro z hz
      rw [abs_of_nonpos hz.2,abs_of_neg hl]
      exact neg_le_neg hz.1
    obtain ⟨z,hz,he⟩ := h t 0 hl hh
    rw [hx] at he
    exact ⟨z,hh _ (Ioo_subset_Icc_self hz),by linarith⟩
  · exact ⟨0,by simp [hz],by simp [hz,hx]⟩
  have hh : ∀ z ∈ Icc 0 t, |z| ≤ |t| := by
    intro z hz
    rw [abs_of_nonneg hz.1,abs_of_pos hr]
    exact hz.2
  obtain ⟨z,hz,he⟩ := h 0 t hr hh
  rw [hx] at he
  exact ⟨z,hh _ (Ioo_subset_Icc_self hz),by simpa using he⟩

theorem speed_estimate (hx : X 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X (v (X t)) t)
    (hv : ContDiffAt ℝ 1 v 0) (h₀ : v 0 = ν) (hν : ν ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      |X t| ≤ |t| ∧ (0 < t → 0 < X t) ∧ (t < 0 → X t < 0) ∧
      |X t-ν*t| ≤ K*t^2 := by
  have ht : Tendsto X (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [hx] using hd.self_of_nhds.continuousAt.tendsto
  have hv' : v 0 ∈ Ioo (0:ℝ) 1 := h₀.symm ▸ hν
  have ho := hv.continuousAt.eventually_mem (Ioo_mem_nhds hv'.1 hv'.2)
  obtain ⟨K,S,hS,hK⟩ := hv.exists_lipschitzOnWith
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X (v (X t)) t ∧
      v (X t) ∈ Ioo (0:ℝ) 1 ∧ X t ∈ S :=
    hd.and (ht.eventually (ho.and hS))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  have h (z : ℝ) (hz : |z| ≤ r) := hb (mem_closedBall_zero_iff.mpr (show ‖z‖ ≤ r from hz))
  have he (t : ℝ) (ht : |t| ≤ r) :
      ∃ z, |z| ≤ |t| ∧ X t = v (X z)*t ∧ v (X z) ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨z,hz,hz'⟩ := secant (v := fun x => v (X x)) hx ht (fun z h' => (h z h').1)
    exact ⟨z,hz,hz',(h z (hz.trans ht)).2.1⟩
  have hn (t : ℝ) (ht : |t| ≤ r) : |X t| ≤ |t| := by
    obtain ⟨z,_,he',hp,hq⟩ := he t ht
    rw [he',abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_left (abs_nonneg t) hq.le
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hr] with t ht
  have ha : |t| ≤ r := mem_closedBall_zero_iff.mp ht
  obtain ⟨z,hz,he',hp,hq⟩ := he t ha
  have hz' := hz.trans ha
  have hm : |v (X z)-ν| ≤ K*|X z| := by
    simpa only [Real.norm_eq_abs,h₀,sub_zero] using hK.norm_sub_le (h z hz').2.2
      (mem_of_mem_nhds hS)
  refine ⟨hn t ha,by rw [he']; exact mul_pos hp,by rw [he']; exact mul_neg_of_pos_of_neg hp,?_⟩
  rw [he',← sub_mul,abs_mul,← sq_abs t,pow_two,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hm.trans ?_) (abs_nonneg _)
  exact mul_le_mul (by simp) ((hn z hz').trans hz) (by positivity) (by positivity)


theorem Data.height_estimate (D : Data g H ψ k c ν ν₁ β d) (hK : 0 < K) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ x in 𝓝 (0:ℝ), ∀ t : ℝ, |x| ≤ |t| → |x-ν*t| ≤ K*t^2 →
      |ψ x-c*ν^2*t^2| ≤ P*|t|^3 := by
  obtain ⟨w,hw,he⟩ := D.leading
  have hc := D.signs.1
  have hv := D.signs.2.1
  have hh : |w 0| < |w 0|+1 := by linarith
  refine ⟨|w 0|+1+2*c*K,by positivity,?_⟩
  filter_upwards [he,hw.continuousAt.abs.eventually (gt_mem_nhds hh)] with x hx hb t ht h'
  have hb' : |w x| ≤ |w 0|+1 := le_of_lt hb
  have hv' : |ν*t| ≤ |t| := by
    rw [abs_mul,abs_of_pos hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2.le
  have h₁ : |x+ν*t| ≤ 2*|t| := (abs_add_le _ _).trans (by linarith)
  have he' : ψ x-c*ν^2*t^2 = x^3*w x + c*(x-ν*t)*(x+ν*t) := by
    rw [hx,id_eq]
    ring
  rw [he']
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul,abs_mul c,abs_of_pos hc]
  have hi := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) ht 3) hb' (abs_nonneg _) (by positivity)
  have hj := mul_le_mul (mul_le_mul_of_nonneg_left h' hc.le) h₁ (abs_nonneg _) (by positivity)
  rw [← sq_abs t] at hj
  linarith only [hi,hj]

theorem Data.derivative_sign (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ x in 𝓝 (0:ℝ), (0 < x → 0 < g x (ψ x)) ∧ (x < 0 → g x (ψ x) < 0) := by
  have hp : 0 < dslope (deriv ψ) 0 0 := by
    rw [dslope_same,D.origin.2.2]
    exact mul_pos (by norm_num) D.signs.1
  have hv : 0 < velocity g ψ 0 := D.active.2.1.symm ▸ D.signs.2.1.1
  have ha := D.curve.deriv.choose_spec.dslope_fslope.continuousAt
  filter_upwards [ha.eventually (lt_mem_nhds hp),D.active.1.continuousAt.eventually
    (lt_mem_nhds hv),D.speed.equation] with x h₁ h₂ he
  have hs : x*dslope (deriv ψ) 0 x = deriv ψ x := by
    simpa [D.origin.2.1] using sub_smul_dslope (deriv ψ) 0 x
  rw [he,← hs]
  exact ⟨fun h => mul_pos h₂ (mul_pos h h₁),
    fun h => mul_neg_of_pos_of_neg h₂ (mul_neg_of_neg_of_pos h h₁)⟩


structure Reference (X : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (c ν r K : ℝ) : Prop where
  radius : 0 < r
  cost : 0 < K
  leading : 0 < c
  active : ν ∈ Ioo (0:ℝ) 1
  zero : X 0 = 0
  start : ψ 0 = 0
  dx : ∀ t, |t| ≤ r → HasDerivAt X (velocity g ψ (X t)) t
  dy : ∀ t, |t| ≤ r → HasDerivAt (ψ ∘ X) (g (X t) (ψ (X t))) t
  right : ∀ t, |t| ≤ r → 0 < t → 0 < X t ∧ 0 < g (X t) (ψ (X t))
  left : ∀ t, |t| ≤ r → t < 0 → X t < 0 ∧ g (X t) (ψ (X t)) < 0
  approximation : ∀ t, |t| ≤ r → |X t-ν*t| ≤ K*t^2
  height : ∀ t, |t| ≤ r → |ψ (X t)-c*ν^2*t^2| ≤ K*|t|^3

theorem Data.reference (D : Data g H ψ k c ν ν₁ β d) :
    ∃ X r K, Reference X g ψ c ν r K := by
  have hv : ContDiffAt ℝ 1 (velocity g ψ) 0 := D.active.1.contDiffAt
  obtain ⟨X,hx,s,hs,hs'⟩ := hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt X (velocity g ψ (X t)) t :=
    by
      filter_upwards [Ioo_mem_nhds (by linarith : 0-s < (0:ℝ)) (by linarith : 0 < 0+s)] with t ht
      exact hs' t ht
  have ht : Tendsto X (𝓝 (0:ℝ)) (𝓝 0) := by simpa [hx] using hd.self_of_nhds.continuousAt.tendsto
  obtain ⟨K,hK,hk⟩ := speed_estimate hx hd hv D.active.2.1 D.signs.2.1
  obtain ⟨P,hP,hp⟩ := D.height_estimate hK
  have hh := hd.and (hk.and (ht.eventually
    (hp.and (D.derivative_sign.and (D.curve.eventually_analyticAt.and D.speed.equation)))))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  have h (t : ℝ) (ht : |t| ≤ r) := hb (mem_closedBall_zero_iff.mpr (show ‖t‖ ≤ r from ht))
  refine ⟨X,r,K+P,hr,by positivity,D.signs.1,D.signs.2.1,hx,D.origin.1,
    fun t ht => (h t ht).1,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h₁,_,_,_,ha,he⟩ := h t ht
    rw [he,mul_comm]
    exact ha.differentiableAt.hasDerivAt.comp t h₁
  · intro t ht hp
    have h₁ := (h t ht).2.1.2.1 hp
    exact ⟨h₁,(h t ht).2.2.2.1.1 h₁⟩
  · intro t ht hn
    have h₁ := (h t ht).2.1.2.2.1 hn
    exact ⟨h₁,(h t ht).2.2.2.1.2 h₁⟩
  · intro t ht
    exact (h t ht).2.1.2.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  intro t ht
  obtain ⟨_,⟨h₁,_,_,h₂⟩,h₃,_⟩ := h t ht
  exact (h₃ t h₁ h₂).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Switching.Two.Paper
