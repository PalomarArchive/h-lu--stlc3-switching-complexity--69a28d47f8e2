module

public import AuxSeed.TwoShear
public import AuxSeed.TwoRoom

@[expose] public section

/-! For every factor ρ > 1 both clock transfers work on a sufficiently
short word. The shear has first derivative the identity at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {ρ : ℝ}

theorem Transport.short {φ : State → State} {ω : State → ℝ} {r : ℝ}
    (H : Transport F G φ ω r) (hr : 0 < r) (hω : ω 0 = 1)
    (hs : ∀ i, ContDiffAt ℝ 1 (F i) 0) (hp : 1 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a : State} (w : Trip F C 0 a), w.time ≤ δ →
      ∃ v : Trip G C (φ 0) (φ a), v.len = w.len ∧ v.time ≤ ρ*w.time := by
  obtain ⟨s,hs',hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (H.rate.continuousAt (x := 0) (gt_mem_nhds (hω.trans_lt hp)))
  obtain ⟨δ,hδ,h⟩ := short_stays (fun i => (hs i).continuousAt) (lt_min hr hs')
  refine ⟨δ,hδ,?_⟩
  intro C hC a w hw
  have hh := h hC w (by simpa using hδ.le) hw
  exact H.trip_upto w hC (hh.imp fun _ h => h.trans (min_le_left _ _))
    (hh.imp fun _ h => le_of_lt (hb (mem_closedBall_zero_iff.mpr (h.trans (min_le_right _ _)))))

theorem Chart.normal_short (H : Chart F G) (hp : 1 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a : State} (w : Trip F C 0 a), w.time ≤ δ →
      ∃ v : Trip G C 0 (H.out a), v.len = w.len ∧ v.time ≤ ρ*w.time := by
  obtain ⟨r,ω,hr,hω,h⟩ := H.forward
  obtain ⟨δ,hδ,h'⟩ := h.short hr hω H.original hp
  refine ⟨δ,hδ,?_⟩
  intro C hC a w hw
  exact cast_witness H.out_zero rfl (h' hC w hw)

theorem Chart.physical_short (H : Chart F G) (hp : 1 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {a : State} (w : Trip G C 0 (H.out a)), w.time ≤ δ →
      ∃ v : Trip F C 0 a, v.len = w.len ∧ v.time ≤ ρ*w.time := by
  obtain ⟨r,ω,hr,hω,h⟩ := H.reverse
  obtain ⟨δ,hδ,h'⟩ := h.short hr hω H.changed hp
  refine ⟨δ,hδ,?_⟩
  intro C hC a w hw
  exact cast_witness H.back_zero (H.inverse _) (h' hC w hw)

def Tangent (φ : State → State) := HasFDerivAt φ (ContinuousLinearMap.id ℝ State) 0

theorem Shear.tangent (J : Shear) (hh : J.H 0 = 0) (ha : J.A 0 0 = 0) (hb : J.B 0 0 = 0) :
    Tangent J.out := by
  have h := (J.out_smooth.contDiffAt (x := 0)).differentiableAt one_ne_zero |>.hasFDerivAt
  have he : fderiv ℝ J.out 0 = ContinuousLinearMap.id ℝ State := by
    apply ContinuousLinearMap.ext
    intro q
    let f := fun t : ℝ => t • q
    have hd : HasDerivAt f q 0 := by simpa [f] using (hasDerivAt_id' (0:ℝ)).smul_const q
    have h' : HasFDerivAt J.out (fderiv ℝ J.out 0) (f 0) := by simpa [f] using h
    have hx := (h'.comp_hasDerivAt (0:ℝ) hd).unique (J.push_deriv hd)
    simpa [push,f,hh,ha,hb] using hx
  rw [he] at h
  exact h

theorem Chart.small_ball (H : Chart F G) (ht : Tangent H.out) (hp : 1 < ρ) :
    ∃ s : ℝ, 0 < s ∧ ∀ q, ‖q‖ ≤ s → ‖H.out q‖ ≤ ρ*‖q‖ := by
  obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (HasFDerivAt.isLittleO ht |>.def (sub_pos.mpr hp))
  refine ⟨s,hs,?_⟩
  intro q hq
  have h := hb (mem_closedBall_zero_iff.mpr hq)
  simp only [H.out_zero,sub_zero,ContinuousLinearMap.id_apply] at h
  change ‖H.out q - q‖ ≤ (ρ-1)*‖q‖ at h
  linarith only [h,norm_le_norm_sub_add (H.out q) q]

end ProofSeedSwitching.Two
