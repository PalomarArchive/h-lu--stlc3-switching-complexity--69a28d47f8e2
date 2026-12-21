module
public import MCSSStatementBase

public import LowExcursion

@[expose] public section

/-! Lipschitz estimates in the height coordinate and scalar comparison on short intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

def rate (f : Plane → Plane) (x y p : ℝ) := (f (x,y)).2 - (f (x,y)).1 * p

lemma residual_reg (hf : AnalyticAt ℝ f 0) {a : ℝ → ℝ} (ha : Flat a) :
    AnalyticAt ℝ (residual f a) 0 := by
  have hh := hf.comp_of_eq (f := fun x => (x,a x)) (analyticAt_id.prod ha.reg)
    (Prod.ext rfl ha.zero)
  exact ((analytic_snd _).comp hh).sub (((analytic_fst _).comp hh).mul ha.reg.deriv)

lemma rate_lip (hf : AnalyticAt ℝ f 0) :
    ∃ K > (0:ℝ), ∃ r > (0:ℝ), ∀ x y z p : ℝ,
      |x| ≤ r → |y| ≤ r → |z| ≤ r → |p| ≤ 1 →
      |rate f x y p - rate f x z p| ≤ K*|y-z| := by
  obtain ⟨L,U,hU,hL⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨2*L+1,by positivity,r,hr,?_⟩
  intro x y z p hx hy hz hp
  have hq (u : ℝ) (hu' : |u| ≤ r) : (x,u) ∈ U :=
    hu (by simp [mem_closedBall,Prod.norm_def,hx,hu'])
  have hh := hL.norm_sub_le (hq y hy) (hq z hz)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_self,
    abs_zero,max_eq_right (abs_nonneg (y-z)),max_le_iff] at hh
  rw [rate,rate,sub_sub_sub_comm,← sub_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hh.1,hh.2,abs_nonneg (y-z),mul_le_of_le_one_right
    (abs_nonneg ((f (x,y)).1-(f (x,z)).1)) hp]

lemma Flat.slope_small {a : ℝ → ℝ} (ha : Flat a) :
    ∀ᶠ x in 𝓝 0, |deriv a x| ≤ 1 :=
  (ha.reg.deriv.continuousAt.abs.eventually
    (gt_mem_nhds (by simp [ha.slope] : |deriv a 0| < 1))).mono fun _ h => le_of_lt h

lemma Flat.value_small {a : ℝ → ℝ} (ha : Flat a) :
    ∀ᶠ x in 𝓝 0, |a x| ≤ |x| := by
  have he := ha.reg.differentiableAt.hasFDerivAt.isLittleO.def (by norm_num : (0:ℝ) < 1)
  have hh : fderiv ℝ a 0 = 0 := by
    ext
    exact ha.slope
  simpa [hh,ha.zero] using he

lemma Flat.close {a b : ℝ → ℝ} (ha : Flat a) (hb : Flat b) (hf : AnalyticAt ℝ f 0) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 0, |rate f x (a x) (deriv a x) - rate f x (b x) (deriv a x)|
        ≤ K * |a x-b x| := by
  obtain ⟨K,hK,r,hr,hl⟩ := rate_lip hf
  refine ⟨K,hK,?_⟩
  filter_upwards [ha.slope_small,ha.value_small,hb.value_small,
    closedBall_mem_nhds (0:ℝ) hr] with x hx hs ht hu
  have he : |x| ≤ r := by simpa using hu
  exact hl _ _ _ _ he (hs.trans he) (ht.trans he) hx

lemma scalar_nonneg {g d : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hk : 0 ≤ K)
    (ht : K*(b-a) < 1) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (d t) t)
    (hs : ∀ t ∈ Ioo a b, g t < 0 → K*g t ≤ d t)
    (h₀ : 0 ≤ g a) : ∀ t ∈ Icc a b, 0 ≤ g t := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg
  have hmin : 0 ≤ g u := by
    by_contra! hn
    have he : a < u := hu.1.lt_of_ne (by intro h; rw [← h] at hn; exact hn.not_ge h₀)
    let A := Icc a u ∩ g ⁻¹' Ici 0
    have hc : IsCompact A := isCompact_Icc.of_isClosed_subset
      ((hg.mono (Icc_subset_Icc_right hu.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨v,hv,hv'⟩ := hc.exists_isMaxOn ⟨a,left_mem_Icc.mpr he.le,h₀⟩ continuousOn_id
    have hv₀ : 0 ≤ g v := hv.2
    have h₂ : v < u := hv.1.2.lt_of_ne (by intro h; rw [h] at hv₀; exact hn.not_ge hv₀)
    have hsub := Ioo_subset_Ioo hv.1.1 hu.2
    obtain ⟨t,h₁,h₃⟩ := mvt h₂ (hg.mono (Icc_subset_Icc hv.1.1 hu.2))
      (fun t ht => hd t (hsub ht))
    have ht' : g t < 0 := lt_of_not_ge fun h' =>
      h₁.1.not_ge (hv' (show t ∈ A from ⟨⟨hv.1.1.trans h₁.1.le,h₁.2.le⟩,h'⟩))
    have h₄ := (mul_le_mul_of_nonneg_left (hm (Ioo_subset_Icc_self (hsub h₁))) hk).trans
      (hs t (hsub h₁) ht')
    have ht'' : K*(u-v) < 1 := (mul_le_mul_of_nonneg_left
      (sub_le_sub hu.2 hv.1.1) hk).trans_lt ht
    linarith only [h₃,hv₀,mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr h₂.le),
      mul_lt_mul_of_neg_right ht'' hn]
  exact fun _ h => hmin.trans (hm h)

lemma scalar_fall {w d : ℝ → ℝ} {σ K c : ℝ} (hσ : 0 < σ) (hk : 0 ≤ K)
    (ht : K*σ < 1) (hc : 0 ≤ c)
    (hw : ∀ t ∈ Icc 0 σ, HasDerivAt w (d t) t) (h₀ : w 0 = 0)
    (hs : ∀ t ∈ Ioo 0 σ, d t ≤ -2*c + K*|w t|) :
    w σ ≤ -c*σ := by
  let g := fun t => -c*t - w t
  have hd (t) (hx : t ∈ Icc 0 σ) : HasDerivAt g (-c - d t) t := by
    simpa only [g,Pi.sub_def,mul_one] using
      ((hasDerivAt_id' t).const_mul (-c)).sub (hw t hx)
  have h₁ := scalar_nonneg (g := g) (d := fun t => -c - d t) hσ.le hk
    (by simpa using ht) (fun _ hu => (hd _ hu).continuousAt.continuousWithinAt)
    (fun _ hu => hd _ (Ioo_subset_Icc_self hu))
  have h₂ : ∀ t ∈ Ioo 0 σ, g t < 0 → K * g t ≤ -c - d t := by
    intro t hu hn
    have hb : |w t| ≤ c*t - g t := by
      unfold g at hn ⊢
      exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg hc hu.1.le]⟩
    linarith only [hs t hu,mul_le_mul_of_nonneg_left hb hk,mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hu.2.le hk).trans ht.le) hc]
  exact sub_nonneg.mp (h₁ h₂ (by simp [g,h₀]) _ (right_mem_Icc.mpr hσ.le))

end Switching.Low

