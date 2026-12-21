module
public import MCSSStatementBase

public import LowGlue

@[expose] public section

/-! Propagation across arbitrary finite words. One clock starts at zero and keeps running through each switch. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}
variable {a d : ℝ → ℝ} {H K : ℝ} {p q : Plane}

def clearance (a d : ℝ → ℝ) (H t : ℝ) (q : Plane) :=
  q.2 - mix (H*t) (a q.1) (d q.1)

def velocity (a d : ℝ → ℝ) (H t : ℝ) (f : Plane → Plane) (q : Plane) :=
  rate f q.1 q.2 (mix (H*t) (deriv a q.1) (deriv d q.1)) + H * (a q.1-d q.1)

def Good (V : Fields ι Plane) (a d : ℝ → ℝ) (H K : ℝ) (q : Plane) : Prop :=
  DifferentiableAt ℝ a q.1 ∧ DifferentiableAt ℝ d q.1 ∧
  ∀ i t, H*t ∈ Icc (0:ℝ) 1 → clearance a d H t q < 0 →
    K * clearance a d H t q ≤ velocity a d H t (V i) q

lemma Guard.local_control [Finite ι] (G : Guard V a d H) (hV : Regular V) :
    ∃ K > (0:ℝ), ∀ᶠ q in 𝓝 (0:Plane), Good V a d H K q := by
  apply bound_eventually
  have h₁ : ∀ᶠ K in atTop, ∀ᶠ q in 𝓝 (0:Plane), ∀ i t, H*t ∈ Icc (0:ℝ) 1 →
      clearance a d H t q < 0 → K * clearance a d H t q ≤ velocity a d H t (V i) q := by
    simp only [eventually_all]
    intro i
    obtain ⟨L,_,r,hr,hl⟩ := rate_lip (hV i)
    filter_upwards [eventually_ge_atTop L] with K hK
    filter_upwards [fst_lim.eventually G.safe,fst_lim.eventually G.upper.nearby,
      fst_lim.eventually G.lower.nearby,closedBall_mem_nhds (0:Plane) hr]
      with q hs ha hd hq t ht hn
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
      Real.norm_eq_abs] at hq
    have hz := (abs_mix ht ha.2.1 hd.2.1).trans hq.1
    have hm := abs_mix ht ha.2.2 hd.2.2
    have he := hl _ _ _ _ hq.1 hq.2 hz hm
    unfold clearance at hn ⊢
    rw [abs_of_neg hn] at he
    unfold velocity
    linarith only [(abs_le.mp he).1,hs i _ ht,mul_le_mul_of_nonpos_right hK hn.le]
  filter_upwards [h₁] with K hK
  filter_upwards [hK,fst_lim.eventually G.upper.nearby,fst_lim.eventually G.lower.nearby]
    with q he ha hd
  exact ⟨ha.1,hd.1,he⟩

lemma clearance_deriv {g : ℝ → Plane} {t u : ℝ}
    (hg : HasDerivAt g (f (g u)) u) (ha : DifferentiableAt ℝ a (g u).1)
    (hd : DifferentiableAt ℝ d (g u).1) :
    HasDerivAt (fun s => clearance a d H (t+s) (g s))
      (velocity a d H (t+u) f (g u)) u := by
  have hx : HasDerivAt (fun s => (g s).1) (f (g u)).1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have hy : HasDerivAt (fun s => (g s).2) (f (g u)).2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hg
  have ht := ((hasDerivAt_id' u).const_add t).const_mul H
  have h₁ := ha.hasDerivAt.comp_of_eq u hx rfl
  have h₂ := hd.hasDerivAt.comp_of_eq u hx rfl
  have h₃ := hy.sub (((ht.const_sub 1).mul h₁).add (ht.mul h₂))
  convert! h₃ using 1
  simp only [velocity,rate,mix,Function.comp_apply]
  ring

lemma arc_guard (s : Arc (V i) p q) (G : Guard V a d H)
    (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) (h₁ : H*(t+s.h) ≤ 1) (h₂ : K*s.h < 1)
    (hgood : ∀ u ∈ Icc 0 s.h, Good V a d H K (s.g u))
    (h₀ : 0 ≤ clearance a d H t p) : 0 ≤ clearance a d H (t+s.h) q := by
  let g := fun u => clearance a d H (t+u) (s.g u)
  let v := fun u => velocity a d H (t+u) (V i) (s.g u)
  have ha : ContinuousOn (fun u => a (s.g u).1) (Icc 0 s.h) :=
    fun u hu => (hgood _ hu).1.continuousAt.tendsto.comp
      (f := fun u => (s.g u).1) (s.cont.fst u hu)
  have hd : ContinuousOn (fun u => d (s.g u).1) (Icc 0 s.h) :=
    fun u hu => (hgood _ hu).2.1.continuousAt.tendsto.comp
      (f := fun u => (s.g u).1) (s.cont.fst u hu)
  have hc : ContinuousOn g (Icc 0 s.h) := by
    unfold g clearance mix
    exact s.cont.snd.sub (((continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id))).mul ha).add
      ((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul hd))
  have hsv (u) (hu : u ∈ Ioo 0 s.h) : HasDerivAt g (v u) u :=
    clearance_deriv (s.deriv hu) (hgood _ (Ioo_subset_Icc_self hu)).1
      (hgood _ (Ioo_subset_Icc_self hu)).2.1
  have hv (u) (hu : u ∈ Ioo 0 s.h) : g u < 0 → K * g u ≤ v u :=
    (hgood _ (Ioo_subset_Icc_self hu)).2.2 i (t+u)
      ⟨mul_nonneg G.pos.le (add_nonneg ht hu.1.le),
       (mul_le_mul_of_nonneg_left (add_le_add_right hu.2.le t) G.pos.le).trans h₁⟩
  have hg : 0 ≤ g 0 := by simpa [g,s.start] using h₀
  simpa [g,s.finish] using scalar_nonneg s.pos.le hK.le (by simpa using h₂)
    hc hsv hv hg _ (right_mem_Icc.mpr s.pos.le)

lemma trip_guard (w : Trip V p q) (G : Guard V a d H)
    (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : H*(t+w.time) ≤ 1) (h₂ : K*w.time < 1)
    (hgood : w.On (Good V a d H K))
    (h₀ : 0 ≤ clearance a d H t p) : 0 ≤ clearance a d H (t+w.time) q := by
  induction w generalizing t with
  | nil => simpa [Trip.time] using h₀
  | cons i s w ih =>
    rw [Trip.time,← add_assoc] at h₁ ⊢
    rw [Trip.time] at h₂
    have h₃ := arc_guard s G hK ht (le_trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.nonneg) G.pos.le) h₁)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.nonneg) hK.le)
        h₂) hgood.1 h₀
    exact ih (add_nonneg ht s.pos.le) h₁
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left s.pos.le) hK.le)
        h₂) hgood.2 h₃

theorem Guard.obstruction [Finite ι] (G : Guard V a d H) (hV : Regular V) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ y : ℝ, y < 0 → (0,y) ∉ all V T := by
  obtain ⟨K,hK,hg⟩ := G.local_control hV
  have he (M : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), M*t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hV.locality hg,small (he H),small (he K)] with T hT h₁ h₂ y hy
  rintro ⟨w,_,hw⟩
  have h₀ : 0 ≤ clearance a d H 0 0 := by simp [clearance,mix,G.upper.zero,G.lower.zero]
  have hh := trip_guard w G hK le_rfl (by rw [zero_add]; exact
    ((mul_lt_mul_of_pos_left hw G.pos).trans h₁).le)
    ((mul_lt_mul_of_pos_left hw hK).trans h₂) (hT _ w hw) h₀
  simp only [clearance,mix,G.upper.zero,G.lower.zero,mul_zero,add_zero,sub_zero] at hh
  exact hy.not_ge hh

end Switching.Low

