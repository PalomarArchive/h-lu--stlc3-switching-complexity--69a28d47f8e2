module
public import MCSSStatementBase

public import TwoCalculus

@[expose] public section

/-! Positive time changes on individual closed arcs. The same control value is kept.
The comparison constant 2 is only used for the order bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

theorem clock_inverse {h ρ : ℝ} (hh : 0 < h) {ω : ℝ → ℝ}
    (hc : ContinuousOn ω (Icc 0 h))
    (hw : ∀ t ∈ Icc 0 h, ω t ∈ Icc (1/2:ℝ) ρ) :
    ∃ (k : ℝ) (g : ℝ → ℝ), 0 < k ∧ k ≤ ρ*h ∧
      g 0 = 0 ∧ g k = h ∧ ContinuousOn g (Icc 0 k) ∧
      ∀ t ∈ Ioo 0 k, g t ∈ Ioo 0 h ∧ HasDerivAt g (ω (g t))⁻¹ t := by
  let v := (Icc 0 h).domRestrict ω ∘ projIcc 0 h hh.le
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  let f := fun t : ℝ => ∫ x in (0:ℝ)..t, v x
  have f0 : f 0 = 0 := by simp [f]
  have fd (t : ℝ) : HasDerivAt f (v t) t := intervalIntegral.integral_hasDerivAt_right
    (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun t => (fd t).continuousAt
  have low {x y : ℝ} (hxy : x ≤ y) : 1/2*(y-x) ≤ f y - f x :=
    mvtLower hxy fc.continuousOn (fun t _ => fd t) (fun t _ => (hw _ (projIcc 0 h hh.le t).2).1)
  have up : f h ≤ ρ*h := by
    simpa [f0] using mvtUpper hh.le fc.continuousOn (fun t _ => fd t)
      (fun t _ => (hw _ (projIcc 0 h hh.le t).2).2)
  have hp : 0 < f h := by linarith [low hh.le]
  have back (x y : ℝ) : |x-y| ≤ 2*|f x-f y| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [low h,neg_le_abs (f x-f y)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [low h,le_abs_self (f x-f y)]
  let g := Function.invFunOn f (Icc 0 h)
  have hg (t : ℝ) (ht : t ∈ Icc 0 (f h)) : g t ∈ Icc 0 h ∧ f (g t) = t :=
    Function.invFunOn_pos (intermediate_value_Icc hh.le fc.continuousOn (by rwa [f0]))
  have lc : LipschitzOnWith 2 g (Icc 0 (f h)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Real.dist_eq,(hg x hx).2,(hg y hy).2] using back (g x) (g y)
  have g0 : g 0 = 0 := by
    have hi := back (g 0) 0
    simpa [(hg 0 ⟨le_rfl,hp.le⟩).2,f0] using hi
  have gh : g (f h) = h := by
    have hi := back (g (f h)) h
    simpa [(hg (f h) ⟨hp.le,le_rfl⟩).2,sub_eq_zero] using hi
  refine ⟨f h,g,hp,up,g0,gh,lc.continuousOn,?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hl,he⟩ := hg _ ht'
  have hn := Icc_mem_nhds ht.1 ht.2
  constructor
  · exact ⟨hl.1.lt_of_ne (by intro e; rw [← e,f0] at he; exact ht.1.ne he),
           hl.2.lt_of_ne (by intro e; rw [e] at he; exact ht.2.ne' he)⟩
  · have eq : v (g t) = ω (g t) := by simp [v,projIcc_of_mem _ hl]
    rw [← eq]
    exact (fd _).of_local_left_inverse (lc.continuousOn.continuousAt hn)
      (by rw [eq]; linarith [(hw _ hl).1])
      (eventually_of_mem hn fun x hx => (hg _ hx).2)

/-- A local pushforward identity, stated directly on differentiable curves. -/
structure Transport (F G : Pair) (φ : State → State) (ω : State → ℝ) (r : ℝ) : Prop where
  cont : Continuous φ
  rate : Continuous ω
  positive : ∀ x, ‖x‖ ≤ r → ω x ∈ Icc (1/2 : ℝ) 2
  push : ∀ {u : ℝ}, PC u → ∀ {f : ℝ → State} {t : ℝ}, ‖f t‖ ≤ r →
    HasDerivAt f (act F u (f t)) t →
    HasDerivAt (φ ∘ f) (ω (f t) • act G u (φ (f t))) t

variable {φ : State → State} {ω : State → ℝ} {r : ℝ}

theorem Transport.leg_upto {ρ : ℝ} (H : Transport F G φ ω r) (s : Leg F u a b)
    (hu : PC u) (hs : s.On (fun x => ‖x‖ ≤ r))
    (hb : s.On (fun x => ω x ≤ ρ)) :
    ∃ s' : Leg G u (φ a) (φ b), s'.h ≤ ρ*s.h := by
  obtain ⟨k,g,hk,ht,h0,h1,hc,hd⟩ := clock_inverse s.pos
    (H.rate.comp_continuousOn s.cont) (fun t he => ⟨(H.positive _ (hs t he)).1,hb t he⟩)
  have hm : MapsTo g (Icc 0 k) (Icc 0 s.h) := by
    intro t h
    rcases h.1.eq_or_lt with e|hl
    · rw [← e,h0]; exact ⟨le_rfl,s.pos.le⟩
    rcases h.2.eq_or_lt with e|hr
    · rw [e,h1]; exact ⟨s.pos.le,le_rfl⟩
    exact Ioo_subset_Icc_self (hd _ ⟨hl,hr⟩).1
  refine ⟨⟨k,hk,(φ ∘ s.g) ∘ g,by simp [h0,s.start],by simp [h1,s.finish],
    (H.cont.comp_continuousOn s.cont).comp hc hm,?_⟩,ht⟩
  intro t he
  obtain ⟨hi,hg⟩ := hd t he
  have hq := hs _ (Ioo_subset_Icc_self hi)
  have heq := (H.push hu hq (s.ode _ hi)).scomp t hg
  have hn : ω (s.g (g t)) ≠ 0 := by linarith [(H.positive _ hq).1]
  simpa only [Function.comp_apply, inv_smul_smul₀ hn] using heq

theorem Transport.trip_upto {ρ : ℝ} (H : Transport F G φ ω r) (w : Trip F C a b)
    (hu : ∀ {u}, C u → PC u) (hs : w.On (fun x => ‖x‖ ≤ r))
    (hb : w.On (fun x => ω x ≤ ρ)) :
    ∃ v : Trip G C (φ a) (φ b), v.len = w.len ∧ v.time ≤ ρ*w.time := by
  induction w with
  | nil => exact ⟨.nil _,rfl,by simp [Trip.time]⟩
  | cons hc s w ih =>
    rw [Trip.On] at hs hb
    obtain ⟨v,hv,ht⟩ := ih hs.2 hb.2
    obtain ⟨s',hs'⟩ := H.leg_upto s (hu hc) hs.1 hb.1
    exact ⟨.cons hc s' v,by simp [Trip.len,hv],by simp only [Trip.time]; linarith⟩

theorem Transport.trip (H : Transport F G φ ω r) (w : Trip F C a b)
    (hu : ∀ {u}, C u → PC u) (hs : w.On (fun x => ‖x‖ ≤ r)) :
    ∃ v : Trip G C (φ a) (φ b), v.len = w.len ∧ v.time ≤ 2*w.time :=
  H.trip_upto w hu hs (hs.imp fun _ h => (H.positive _ h).2)

/-- Uniform boundedness of convex combinations on one ball. -/
theorem act_small (hF : ∀ i, ContinuousAt (F i) 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 (0 : State), ∀ u, PC u → ‖act F u x‖ ≤ M := by
  let M := ‖F false 0‖ + ‖F true 0‖ + 1
  have ha : ‖F false 0‖ < M := by unfold M; linarith [norm_nonneg (F true 0)]
  have hb : ‖F true 0‖ < M := by unfold M; linarith [norm_nonneg (F false 0)]
  refine ⟨M,(norm_nonneg _).trans_lt ha,?_⟩
  filter_upwards [(hF false).norm.eventually (gt_mem_nhds ha),
    (hF true).norm.eventually (gt_mem_nhds hb)] with x hx hy
  intro u hu
  obtain ⟨hp,hq⟩ := wt_mem hu
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg (sub_nonneg.mpr hq)]
  change ‖F false x‖ < M at hx
  change ‖F true x‖ < M at hy
  linarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left hy.le hp]

theorem short_stays (hF : ∀ i, ContinuousAt (F i) 0) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a b : State} (w : Trip F C a b), ‖a‖ ≤ δ → w.time ≤ δ →
      w.On (fun x => ‖x‖ ≤ r) := by
  obtain ⟨M,hM,hm⟩ := act_small hF
  obtain ⟨l,hl,hb⟩ := Metric.mem_nhds_iff.mp hm
  let s := min (l/2) r
  have hs : 0 < s := lt_min (by positivity) hr
  let δ := s / (2*(1+M))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro C hC a b w ha hw
  have ht : ‖a‖ + M*w.time < s := by
    have ht' : δ * (2*(1+M)) = s := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hw hM.le]
  have hv (u : ℝ) (hu : C u) (x : State) (hx : ‖x‖ ≤ s) : ‖act F u x‖ ≤ M := by
    have hl' : ‖x‖ < l := by linarith [(hx.trans (min_le_left _ _))]
    exact hb (show x ∈ ball 0 l by simpa using hl') u (hC hu)
  exact (w.stays hM.le hv ht).imp fun _ h => le_trans h.le (min_le_right _ _)

end Switching.Two
