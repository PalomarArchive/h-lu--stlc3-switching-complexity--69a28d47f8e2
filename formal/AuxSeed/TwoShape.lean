module

public import AuxSeed.TwoLocal

@[expose] public section

/-! Quantitative local hypotheses for a two-field system in coordinates (x,e,w).
Here u=2p-1 is the velocity in the new clock, and v is the velocity (in that
clock) that cancels the e derivative on e=w=0. It differs from the active-time
velocity in the paper. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {r M : ℝ}

structure Shape (F : Pair) (k : ℕ) where
  order : 4 ≤ k
  smooth : ∀ i, ContDiffAt ℝ 1 (F i) 0
  r : ℝ
  pos : 0 < r
  M : ℝ
  big : 100 ≤ M
  B : ℝ → ℝ
  v : ℝ → ℝ
  localB : ∀ x, |x| ≤ r → ContinuousAt B x ∧ B x ∈ Icc (1:ℝ) 3
  localv : ∀ x, |x| ≤ r → ContinuousAt v x ∧ v x ∈ Icc (1/4:ℝ) (3/4)
  slope : ∀ x y, |x| ≤ r → |y| ≤ r →
    |x-y|/100 ≤ |v x-v y| ∧ |v x-v y| ≤ 10*|x-y|
  dx : ∀ u, PC u → ∀ q, ‖q‖ ≤ r → (act F u q).1 = u
  horiz : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    |(act F u q).2.1 - q.1*B q.1*(v q.1-u)| ≤ M*(|q.2.1| + |q.2.2|)
  low : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    wt u*q.2.1^2/8 - M*(|q.1|^(2*k) + |q.2.2|) ≤ (act F u q).2.2
  high : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    (act F u q).2.2 ≤ wt u*(M*q.2.1^2 - |q.1|^(2*k)/8) +
      M*(|q.1|^(2*k+1) + |q.2.1|^(k+1) + |q.2.2|)

def Slice (F : Pair) (k : ℕ) (M x e : ℝ) : Prop :=
  -M*|x|^(2*k) ≤ (F false (x,e,0)).2.2 ∧
  (F false (x,e,0)).2.2 ≤ M*(|x|^(2*k+1)+|e|^(k+1)) ∧
  e^2/8-M*|x|^(2*k) ≤ (F true (x,e,0)).2.2 ∧
  (F true (x,e,0)).2.2 ≤ M*e^2 - |x|^(2*k)/8

theorem Slice.weaken {M M' x e : ℝ} (h : Slice F k M x e) (hh : M ≤ M') :
    Slice F k M' x e := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hx := mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg x) (2*k))
  exact ⟨by linarith, hb.trans (by gcongr), by linarith,hd.trans (by gcongr)⟩

theorem Slice.blend {x e : ℝ} (h : Slice F k M x e) (hm : 0 ≤ M) (hu : PC u) :
    wt u*e^2/8 - M*|x|^(2*k) ≤ (act F u (x,e,0)).2.2 ∧
    (act F u (x,e,0)).2.2 ≤ wt u*(M*e^2 - |x|^(2*k)/8) +
      M*(|x|^(2*k+1)+|e|^(k+1)) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  obtain ⟨hp,hq⟩ := wt_mem hu
  have hr := sub_nonneg.mpr hq
  simp only [act,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hc hp]
  · linarith only [mul_le_mul_of_nonneg_left hb hr,mul_le_mul_of_nonneg_left hd hp,
      mul_nonneg hp (show 0 ≤ M*(|x|^(2*k+1)+|e|^(k+1)) by positivity)]

theorem slope_controls {v : ℝ → ℝ} {d : ℝ}
    (h : ContDiffAt ℝ 1 v 0) (hd : HasDerivAt v d 0)
    (h1 : 1/20 ≤ |d|) (h2 : |d| ≤ 9) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, |x| ≤ r → |y| ≤ r →
    |x-y|/100 ≤ |v x-v y| ∧ |v x-v y| ≤ 10*|x-y| := by
  have hs := (h.hasStrictDerivAt hd one_ne_zero).hasStrictFDerivAt
  have hε := (hasStrictFDerivAt_iff_isLittleO.mp hs).def (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hε
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy
  have hxy := hb (show (x,y) ∈ closedBall ((0,0) : ℝ × ℝ) δ by
    simpa [dist_eq_norm,norm_prod_le_iff] using And.intro hx hy)
  change ‖v x - v y - (x-y) • d‖ ≤ 1/100*‖x-y‖ at hxy
  simp only [Real.norm_eq_abs,smul_eq_mul] at hxy
  have hm := abs_sub_le (v x-v y) ((x-y)*d) 0
  have hn := abs_sub_le ((x-y)*d) (v x-v y) 0
  rw [abs_sub_comm ((x-y)*d) (v x-v y)] at hn
  simp only [sub_zero,abs_mul] at hm hn
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (x-y)),abs_nonneg (x-y)]
  · linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem act_lipschitz (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ ∀ u, PC u → ∀ a b : State, ‖a‖ ≤ r → ‖b‖ ≤ r →
      ‖act F u a-act F u b‖ ≤ L*‖a-b‖ := by
  obtain ⟨K₀,A,hA,h₀⟩ := (hF false).exists_lipschitzOnWith
  obtain ⟨K₁,B,hB,h₁⟩ := (hF true).exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hA hB)
  refine ⟨K₀+K₁,r,by positivity,hr,?_⟩
  intro u hu x y h1 h2
  have hx := hb (mem_closedBall_zero_iff.mpr h1)
  have hy := hb (mem_closedBall_zero_iff.mpr h2)
  obtain ⟨hp,hq⟩ := wt_mem hu
  rw [act,act,add_sub_add_comm,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg (sub_nonneg.mpr hq),add_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-wt u ≤ 1)).trans
    (h₀.norm_sub_le hx.1 hy.1)) ((mul_le_of_le_one_left (norm_nonneg _) hq).trans
    (h₁.norm_sub_le hx.2 hy.2))

/-- Construct the local estimates from the fields on a two-dimensional graph.
The horizontal conditions are required only on one curve. -/
theorem shape_of_slice (hk : 4 ≤ k) (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0)
    {B v : ℝ → ℝ} {d : ℝ}
    (hB : ContDiffAt ℝ 1 B 0) (hv : ContDiffAt ℝ 1 v 0)
    (hB0 : B 0 ∈ Ioo (1:ℝ) 3) (hv0 : v 0 ∈ Ioo (1/4:ℝ) (3/4))
    (hd : HasDerivAt v d 0) (hd1 : 1/20 ≤ |d|) (hd2 : |d| ≤ 9)
    (hx : ∀ᶠ q in 𝓝 (0 : State), (F false q).1 = -1 ∧ (F true q).1 = 1)
    (hy : ∀ᶠ x in 𝓝 (0:ℝ), (F false (x,0,0)).2.1 = x*B x*(v x+1) ∧
      (F true (x,0,0)).2.1 = x*B x*(v x-1))
    (hz : ∃ M : ℝ, ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ), Slice F k M q.1 q.2) :
    ∃ J : Shape F k, J.B = B ∧ J.v = v := by
  obtain ⟨M,hs⟩ := hz
  obtain ⟨L,l,hl,hl',hli⟩ := act_lipschitz hF
  obtain ⟨s,hs',hd'⟩ := slope_controls hv hd hd1 hd2
  have h1 : ∀ᶠ x in 𝓝 (0:ℝ), (ContinuousAt B x ∧ B x ∈ Icc (1:ℝ) 3) ∧
      (ContinuousAt v x ∧ v x ∈ Icc (1/4:ℝ) (3/4)) ∧
      (F false (x,0,0)).2.1 = x*B x*(v x+1) ∧ (F true (x,0,0)).2.1 = x*B x*(v x-1) := by
    filter_upwards [hB.eventually (by simp),hv.eventually (by simp),
      hB.continuousAt.eventually_mem (Icc_mem_nhds hB0.1 hB0.2),
      hv.continuousAt.eventually_mem (Icc_mem_nhds hv0.1 hv0.2),hy] with x a b c d f
    exact ⟨⟨a.continuousAt,c⟩,⟨b.continuousAt,d⟩,f⟩
  obtain ⟨a,ha,ha'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h1
  obtain ⟨b,hb,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨c,hc,hc'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let r := min (min a b) (min c (min l s))
  have hr : 0 < r := by unfold r; positivity
  have ra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have rb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have rc : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have rl : r ≤ l := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rs : r ≤ s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let D := max 100 (max L M)
  have hbD : 100 ≤ D := le_max_left _ _
  have hD : 0 ≤ D := by linarith
  have hL : L ≤ D := le_max_of_le_right (le_max_left _ _)
  have hM : M ≤ D := le_max_of_le_right (le_max_right _ _)
  have hvv (x : ℝ) (he : |x| ≤ r) :=
    ha' (show x ∈ closedBall (0:ℝ) a by simpa using he.trans ra)
  have hli' (u : ℝ) (hu : PC u) (p q : State) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) :=
    (hli u hu p q (hp.trans rl) (hq.trans rl)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hver (u : ℝ) (hu : PC u) (q : State) (hq : ‖q‖ ≤ r) :
      wt u*q.2.1^2/8 - D*(|q.1|^(2*k) + |q.2.2|) ≤ (act F u q).2.2 ∧
      (act F u q).2.2 ≤ wt u*(D*q.2.1^2 - |q.1|^(2*k)/8) +
      D*(|q.1|^(2*k+1) + |q.2.1|^(k+1) + |q.2.2|) := by
    obtain ⟨hu₁,hu₂,_⟩ := box.mp hq
    have sl : Slice F k M q.1 q.2.1 :=
      hb' (show (q.1,q.2.1) ∈ closedBall (0,0) b by
        simpa [dist_eq_norm,norm_prod_le_iff] using And.intro (hu₁.trans rb) (hu₂.trans rb))
    obtain ⟨hlo,hhi⟩ := (sl.weaken hM).blend hD hu
    have hz' := (box.mp (hli' u hu q (q.1,q.2.1,0) hq
      (box.mpr ⟨hu₁,hu₂,by simpa using hr.le⟩))).2.2
    simp only [Prod.snd_sub] at hz'
    have hq' : ‖q-(q.1,q.2.1,(0:ℝ))‖ ≤ |q.2.2| := by simp [norm_prod_le_iff]
    obtain ⟨he1,he2⟩ := abs_le.mp (hz'.trans (mul_le_mul_of_nonneg_left hq' hD))
    constructor <;> linarith only [hlo,hhi,he1,he2]
  refine ⟨⟨hk,hF,r,hr,D,hbD,B,v,fun _ h => (hvv _ h).1,fun _ h => (hvv _ h).2.1,
    fun _ _ h g => hd' _ _ (h.trans rs) (g.trans rs),?_,?_,
    fun u hu q hq => (hver u hu q hq).1,fun u hu q hq => (hver u hu q hq).2⟩,rfl,rfl⟩
  · intro u _ q hq
    obtain ⟨h0,h1⟩ := hc' (mem_closedBall_zero_iff.mpr (hq.trans rc))
    simp [act,h0,h1,wt]
    ring
  · intro u hu q hq
    have hqx := (box.mp hq).1
    obtain ⟨h0,h1⟩ := (hvv _ hqx).2.2
    have he : (act F u (q.1,0,0)).2.1 = q.1*B q.1*(v q.1-u) := by
      simp [act,h0,h1,wt]
      ring
    rw [← he]
    have hb := (box.mp (hli' u hu q (q.1,0,0) hq
      (box.mpr ⟨hqx,by simpa using hr.le,by simpa using hr.le⟩))).2.1
    exact hb.trans (mul_le_mul_of_nonneg_left (by
      simp [norm_prod_le_iff,abs_nonneg,add_nonneg]) hD)

end ProofSeedSwitching.Two
