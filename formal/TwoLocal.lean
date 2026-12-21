module
public import MCSSStatementBase

public import TwoClock

@[expose] public section

/-! A local flow chosen for each *constant* amplitude, with one uniform small box.
We only need joint continuity in duration and initial state for a fixed amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

open scoped NNReal

structure Supply (F : Pair) where
  rad : ℝ
  pos : 0 < rad
  go : ℝ → State × ℝ → State
  cont : ∀ u, PC u → ContinuousOn (go u) (closedBall 0 rad ×ˢ Icc 0 rad)
  start : ∀ u, PC u → ∀ a, ‖a‖ ≤ rad → go u (a,0) = a
  deriv : ∀ u, PC u → ∀ a, ‖a‖ ≤ rad → ∀ t ∈ Ioo 0 rad,
    HasDerivAt (fun s => go u (a,s)) (act F u (go u (a,t))) t

theorem supply_exists (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0) : Nonempty (Supply F) := by
  obtain ⟨K₀,A,hA,h₀⟩ := (hF false).exists_lipschitzOnWith
  obtain ⟨K₁,B,hB,h₁⟩ := (hF true).exists_lipschitzOnWith
  obtain ⟨M,hM,hf⟩ := act_small (fun i => (hF i).continuousAt)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hA (inter_mem hB hf))
  let δ := r / (2*(1+M))
  have hd : 0 < δ := by unfold δ; positivity
  have hm : M*δ ≤ r - δ := by
    have hh : δ * (2*(1+M)) = r := div_mul_cancel₀ _ (by positivity)
    linarith
  have hδ : δ ≤ r := by linarith [mul_pos hM hd]
  let R : ℝ≥0 := ⟨r,hr.le⟩
  let S : ℝ≥0 := ⟨δ,hd.le⟩
  let L : ℝ≥0 := ⟨M,hM.le⟩
  let t₀ : Icc 0 δ := ⟨0,le_rfl,hd.le⟩
  have hh (u : ℝ) (hu : PC u) : IsPicardLindelof (fun _ => act F u)
      t₀ (0 : State) R S L (K₀+K₁) := by
    apply IsPicardLindelof.of_time_independent
    · exact fun _ hx => (hb hx).2.2 _ hu
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      obtain ⟨hp,hq⟩ := wt_mem hu
      rw [dist_eq_norm,act,act,add_sub_add_comm,← smul_sub,← smul_sub]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg (sub_nonneg.mpr hq),
        NNReal.coe_add,add_mul,dist_eq_norm]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-wt u ≤ 1)).trans
        (h₀.norm_sub_le (hb hx).1 (hb hy).1))
        ((mul_le_of_le_one_left (norm_nonneg _) hq).trans
        (h₁.norm_sub_le (hb hx).2.1 (hb hy).2.1))
    · change M * max (δ - 0) (0 - 0) ≤ r - δ
      simpa [max_eq_left hd.le] using hm
  choose α hα using fun u (h : PC u) =>
    (hh u h).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  classical
  let g := fun u => if h : PC u then α u h else fun _ => (0:State)
  refine ⟨⟨δ,hd,g,?_,?_,?_⟩⟩
  · intro u hu
    simp only [g,dite_eq_left hu]
    exact (hα u hu).2
  · intro u hu a ha
    simp only [g,dite_eq_left hu]
    exact ((hα u hu).1 a (mem_closedBall_zero_iff.mpr ha)).1
  · intro u hu a ha t ht
    simp only [g,dite_eq_left hu]
    exact (((hα u hu).1 a (mem_closedBall_zero_iff.mpr ha)).2 _ (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)

def Supply.leg (S : Supply F) (hu : PC u) (ha : ‖a‖ ≤ S.rad) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ S.rad) : Leg F u a (S.go u (a,t)) where
  h := t
  pos := ht
  g := fun x => S.go u (a,x)
  start := S.start _ hu _ ha
  finish := rfl
  cont := (S.cont _ hu).comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ⟨mem_closedBall_zero_iff.mpr ha,hx.1,hx.2.trans ht'⟩)
  ode := fun _ hr => S.deriv _ hu _ ha _ ⟨hr.1,hr.2.trans_le ht'⟩

theorem Supply.cont_go {X : Type*} [TopologicalSpace X] (S : Supply F) (hu : PC u)
    {a : X → State} {t : X → ℝ} {A : Set X} (ha : ContinuousOn a A) (ht : ContinuousOn t A)
    (hs : ∀ z ∈ A, ‖a z‖ ≤ S.rad ∧ t z ∈ Icc 0 S.rad) :
    ContinuousOn (fun z => S.go u (a z,t z)) A :=
  (S.cont _ hu).comp (ha.prodMk ht) fun _ hz =>
    ⟨mem_closedBall_zero_iff.mpr (hs _ hz).1,(hs _ hz).2⟩

def Leg.trip (s : Leg F u a b) (hu : C u) : Trip F C a b := .cons hu s (.nil _)
@[simp] theorem Leg.trip_time (s : Leg F u a b) (hu : C u) :
    (s.trip hu).time = s.h := by simp [trip,Trip.time]
@[simp] theorem Leg.trip_len (s : Leg F u a b) (hu : C u) :
    (s.trip hu).len = 1 := rfl

/-- Identifies a physical pair with the equations used in the estimates. -/
structure Chart (F G : Pair) where
  out : State → State
  back : State → State
  inverse : ∀ a, back (out a) = a
  axis : ∀ z, out (0,0,z) = (0,0,z)
  smooth : ContDiffAt ℝ 1 out 0
  original : ∀ i, ContDiffAt ℝ 1 (F i) 0
  changed : ∀ i, ContDiffAt ℝ 1 (G i) 0
  forward : ∃ (r : ℝ) (ω : State → ℝ), 0 < r ∧ ω 0 = 1 ∧ Transport F G out ω r
  reverse : ∃ (r : ℝ) (ω : State → ℝ), 0 < r ∧ ω 0 = 1 ∧ Transport G F back ω r

theorem cast_witness {p q : State} {n : ℕ} {t : ℝ} (ha : a = p) (hb : b = q)
    (h : ∃ v : Trip F C a b, v.len = n ∧ v.time ≤ t) :
    ∃ v : Trip F C p q, v.len = n ∧ v.time ≤ t := by
  subst p q; exact h

namespace Chart
variable (H : Chart F G)
@[simp] theorem out_zero : H.out 0 = 0 := H.axis 0
@[simp] theorem back_zero : H.back 0 = 0 := by simpa using H.inverse 0

theorem to_normal (H : Chart F G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a : State} (w : Trip F C 0 a), w.time ≤ δ →
      ∃ v : Trip G C 0 (H.out a), v.len = w.len ∧ v.time ≤ 2*w.time := by
  obtain ⟨r,ω,hr,_,ht⟩ := H.forward
  obtain ⟨δ,hδ,hs⟩ := short_stays (fun i => (H.original i).continuousAt) hr
  refine ⟨δ,hδ,?_⟩
  intro C hC a w hw
  exact cast_witness H.out_zero rfl <| ht.trip w hC (hs hC w (by simpa using hδ.le) hw)

theorem to_real (H : Chart F G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a : State} (w : Trip G C 0 (H.out a)), w.time ≤ δ →
      ∃ v : Trip F C 0 a, v.len = w.len ∧ v.time ≤ 2*w.time := by
  obtain ⟨r,ω,hr,_,ht⟩ := H.reverse
  obtain ⟨δ,hδ,hs⟩ := short_stays (fun i => (H.changed i).continuousAt) hr
  refine ⟨δ,hδ,?_⟩
  intro C hC a w hw
  exact cast_witness H.back_zero (H.inverse _) <| ht.trip w hC (hs hC w (by simpa using hδ.le) hw)

end Chart

end Switching.Two
