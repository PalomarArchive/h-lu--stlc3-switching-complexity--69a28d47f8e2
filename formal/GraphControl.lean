module
public import MCSSStatementBase

public import GraphMovement

@[expose] public section

/-! Bounds on the graph variables along the signed minus-flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


structure Control (K : ℝ) (p : Plane) : Prop where
  x : |(trace p).1| ≤ K*‖p‖
  e : |(trace p).2.1| ≤ K*‖p‖
  shift : |(rate p).2.1| ≤ K*‖p‖
  tail : tail_size (trace p).1 (trace p).2.1 ≤ K
  normal : |(rate p).2.2| ≤ |wm (trace p).1 (trace p).2.1| + K*|(trace p).2.2|

theorem variation :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝 (0:State),
      |(raw false q).2.2| ≤ |wm q.1 q.2.1|+K*|q.2.2| := by
  obtain ⟨K,S,hS,hK⟩ := raw_smooth.snd.snd.exists_lipschitzOnWith
  have ht : Tendsto planeProj (𝓝 (0:State)) (𝓝 0) :=
    planeProj_smooth.continuousAt.tendsto
  refine ⟨K,by positivity,?_⟩
  filter_upwards [hS,ht.eventually hS] with q hq hp
  have hv : ‖q-planeProj q‖ = |q.2.2| := by
    simp [planeProj,Prod.norm_def,abs_nonneg]
  have h : |(raw false q).2.2-(raw false (planeProj q)).2.2| ≤ K*‖q-planeProj q‖ :=
    hK.norm_sub_le hq hp
  rw [hv,planeProj,raw_minus] at h
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem ev_small {u : Plane → ℝ} {a : ℝ} (hu : ContinuousAt u 0) (ha : u 0 < a) :
    ∀ᶠ p in 𝓝 (0:Plane), u p ≤ a :=
  (hu.eventually (gt_mem_nhds ha)).mono (fun _ hp => (show u _ < a from hp).le)

theorem control : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (0:Plane), Control K p := by
  obtain ⟨X,hX,hx⟩ := near_linear (f := fun p => (trace p).1) trace_smooth.fst (by simp)
  obtain ⟨Y,hY,hy⟩ := near_linear (f := fun p => (trace p).2.1) trace_smooth.snd.fst (by simp)
  obtain ⟨Z,hZ,hz⟩ := near_linear (f := fun p => (rate p).2.1) rate_smooth.snd.fst rate_origin
  obtain ⟨W,hW,hw⟩ := variation
  have ht : Tendsto trace (𝓝 (0:Plane)) (𝓝 0) := by
    simpa only [trace_zero] using trace_smooth.continuousAt.tendsto
  let g := fun p => tail_size (trace p).1 (trace p).2.1
  have hg : ContinuousAt g 0 := by
    have h := trace_smooth.fst.continuousAt.prodMk trace_smooth.snd.fst.continuousAt
    exact tail_size_cont.continuousAt.comp (f := fun p => ((trace p).1,(trace p).2.1)) h
  let J := 1+X+Y+Z+W+|g 0|
  have h₀ : g 0 < J := by unfold J; linarith [le_abs_self (g 0)]
  have h₁ : 1 ≤ J := by unfold J; linarith [abs_nonneg (g 0)]
  have h₂ : X ≤ J ∧ Y ≤ J ∧ Z ≤ J ∧ W ≤ J := by
    unfold J
    exact ⟨by linarith [abs_nonneg (g 0)],by linarith [abs_nonneg (g 0)],
      by linarith [abs_nonneg (g 0)],by linarith [abs_nonneg (g 0)]⟩
  refine ⟨J,h₁,?_⟩
  filter_upwards [hx,hy,hz,ht.eventually hw,ev_small hg h₀]
    with p h₃ h₄ h₅ h₆ h₇
  refine ⟨?_,?_,?_,?_,?_⟩
  · change |(trace p).1| ≤ X*‖p‖ at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right h₂.1 (norm_nonneg p))
  · change |(trace p).2.1| ≤ Y*‖p‖ at h₄
    exact h₄.trans (mul_le_mul_of_nonneg_right h₂.2.1 (norm_nonneg p))
  · change |(rate p).2.1| ≤ Z*‖p‖ at h₅
    exact h₅.trans (mul_le_mul_of_nonneg_right h₂.2.2.1 (norm_nonneg p))
  · change g p ≤ J
    exact h₇
  change |-(raw false (trace p)).2.2| ≤ _
  rw [abs_neg]
  exact h₆.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂.2.2.2
    (abs_nonneg (trace p).2.2)))
end Switching.Two.Affine.Graph
