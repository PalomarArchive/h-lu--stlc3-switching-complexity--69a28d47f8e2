module
public import MCSSStatementBase

public import LowReverse

@[expose] public section

/-! Uniqueness for field germs. No smoothness is required outside a
neighborhood of the origin. The signed flow is inverted in that neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {h T : ℝ}

variable [CompleteSpace E]

lemma unique_near (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × E), ∀ b c, Segment f p.1 p.2 b → Segment f p.1 p.2 c → b = c := by
  obtain ⟨K,U,hU,hK⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  let M := ‖f 0‖+1
  have hp : 0 ≤ M := by unfold M; positivity
  obtain ⟨r,hr,he⟩ := nr (Eventually.and hU (hf.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖f 0‖ < M by unfold M; linarith))))
  have h₁ : Continuous (fun p : ℝ × E => ‖p.2‖+M*p.1) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds (a := r)
    (by simpa using hr))] with p ht b c hb hc
  obtain ⟨hh,g,hg,rfl,hg'⟩ := hb
  obtain ⟨_,k,hk,rfl,hk'⟩ := hc
  have inside {z : E} (l : Arc f p.2 z) (hs : l.h = p.1) (t) (hm : t ∈ Icc 0 p.1) : l.g t ∈ U := by
    rw [← hs] at hm
    have hv := l.stays hp (r := r) (fun x hx => (he x hx).2.le) (by rw [hs]; exact ht) t hm
    exact (he _ (hv.trans (by rw [hs]; exact le_of_lt ht))).1
  have hr' (t : ℝ) (hu : t ∈ Ico 0 p.1) : Icc 0 p.1 ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)
  have hs := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => U) (fun _ _ => hK) (fun t hu => (hg' t hu).continuousWithinAt)
    (fun t hu => (hg' _ (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (hr' t hu))
    (fun t hu => inside ⟨p.1,hh,g,hg,rfl,hg'⟩ rfl t (Ico_subset_Icc_self hu))
    (fun t hu => (hk' t hu).continuousWithinAt)
    (fun t hu => (hk' _ (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (hr' t hu))
    (fun t hu => inside ⟨p.1,hh,k,hk,rfl,hk'⟩ rfl t (Ico_subset_Icc_self hu))
    (hg.trans hk.symm)
  exact hs (right_mem_Icc.mpr hh.le)

theorem flow_inverse (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × E), flow f (-p.1,flow f p) = p.2 := by
  have hu : Tendsto (fun p : ℝ × E => (-p.1,flow f p)) (𝓝 0) (𝓝 0) :=
    (lim_zero continuousAt_fst.neg (by simp)).prodMk_nhds (flow_lim hf)
  filter_upwards [flow_forward hf,flow_back hf,hu.eventually (flow_back hf),
    hu.eventually (flow_forward hf),hu.eventually (unique_near hf),
    (continuousAt_fst.tendsto.prodMk_nhds (flow_lim hf)).eventually (unique_near hf.neg),continuousAt_snd.tendsto.eventually (flow_start hf)]
    with ⟨t,x⟩ h₁ h₂ h₃ h₄ h₅ h₆ h₀
  dsimp only at *
  rcases lt_trichotomy t 0 with ht|ht|ht
  · obtain ⟨s,hs⟩ := h₂ ht
    obtain ⟨l,hl⟩ := h₄ (neg_pos.mpr ht)
    exact h₅ _ _ (l.seg hl) (s.seg hs)
  · subst t
    simp [h₀]
  obtain ⟨s,hs⟩ := h₁ ht
  obtain ⟨l,hl⟩ := h₃ (neg_neg_of_pos ht)
  rw [neg_neg] at hl
  exact h₆ _ _ (l.seg hl).reverse (s.seg hs).reverse

theorem Regular.path_unique [Finite ι] (hV : Regular V) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ w : List (ι × ℝ), Physical.duration w < T →
      ∀ b c, Path V w 0 b → Path V w 0 c → b = c := by
  obtain ⟨r,hr,hu⟩ := box (eventually_all.mpr fun i => unique_near (hV i))
  filter_upwards [small (gt_mem_nhds hr),hV.locality (closedBall_mem_nhds (0:E) hr)]
    with T ht hl w hw b c hb hc
  suffices h : ∀ a (m : Trip V 0 a), m.time+Physical.duration w < T →
      Path V w a b → Path V w a c → b = c by
    exact h 0 (.nil _) (by simpa [Trip.time] using hw) hb hc
  clear hw hb hc
  induction w with
  | nil =>
    intro a _ _ h h'
    exact (show a = b from h).symm.trans h'
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    rintro a m h ⟨x,hx,hb⟩ ⟨y,hy,hc⟩
    obtain ⟨v,_,hv⟩ := hb.trip
    have h₁ := hv ▸ v.nonneg
    rw [Physical.duration] at h
    have ht' : t ≤ r := by linarith [m.nonneg]
    have ha := Trip.On.last (hl _ m (by linarith [hx.1]))
    obtain rfl := hu t a (by rw [abs_of_pos hx.1]; exact ht') (mem_closedBall_zero_iff.mp ha)
      i x y hx hy
    obtain ⟨l,_,he⟩ := Path.trip (V := V) (w := [(i,t)]) (a := a) (b := x) ⟨x,hx,rfl⟩
    obtain ⟨u,_,hu⟩ := m.append l
    simp only [Physical.duration,add_zero] at he
    exact ih _ u (by linarith only [h,hu,he]) hb hc

end Switching.Low
