import SharpJoin

/-! Directly specified flows of the physical fields. A segment has
strictly positive duration and solves the equation on the closed interval
with one-sided derivatives at the ends. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

def Segment (f : State → State) (h : ℝ) (a b : State) : Prop :=
  0 < h ∧ ∃ g : ℝ → State, g 0 = a ∧ g h = b ∧
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t

theorem closed_interval {g : ℝ → State} (hf : Continuous f) (hh : 0 < h)
    (hc : ContinuousOn g (Icc 0 h)) (hd : ∀ t ∈ Ioo 0 h, HasDerivAt g (f (g t)) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t := by
  intro t ht
  have h₀ : DifferentiableOn ℝ g (Ioo 0 h) := fun t ht =>
    (hd t ht).differentiableAt.differentiableWithinAt
  have h₁ := hc t ht
  have h₂ := (hf.continuousAt (x := g t)).comp_continuousWithinAt h₁
  rcases ht.1.eq_or_lt with rfl|h
  · have h₃ := h₂.mono_of_mem_nhdsWithin (s := Ioi 0)
      (mem_of_superset (Ioo_mem_nhdsGT hh) Ioo_subset_Icc_self)
    have h₄ := hasDerivWithinAt_Ici_of_tendsto_deriv h₀ (h₁.mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hh) (h₃.tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsGT hh)
        (fun _ hx => (hd _ hx).deriv.symm)))
    exact h₄.mono Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with rfl|h'
  · have h₃ := h₂.mono_of_mem_nhdsWithin (s := Iio t)
      (mem_of_superset (Ioo_mem_nhdsLT hh) Ioo_subset_Icc_self)
    have h₄ := hasDerivWithinAt_Iic_of_tendsto_deriv h₀ (h₁.mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT hh) (h₃.tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsLT hh)
        (fun _ hx => (hd _ hx).deriv.symm)))
    exact h₄.mono Icc_subset_Iic_self
  exact (hd _ ⟨h,h'⟩).hasDerivWithinAt

theorem segment_iff (hf : Continuous (act F u)) :
    Segment (act F u) h a b ↔ ∃ p : Leg F u a b, p.h = h := by
  constructor
  · rintro ⟨hp,g,h₁,h₂,hd⟩
    exact ⟨⟨h,hp,g,h₁,h₂,fun _ ht => (hd _ ht).continuousWithinAt,fun _ ht =>
      (hd _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.pos,p.g,p.start,p.finish,closed_interval hf p.pos p.cont p.ode⟩

theorem Segment.join (hf : Continuous f) (h₁ : Segment f h a b) (h₂ : Segment f d b c) :
    Segment f (h+d) a c := by
  let F : Pair := fun _ => f
  have he : act F 1 = f := funext fun a => act_right F a
  have hc : Continuous (act F 1) := he.symm ▸ hf
  rw [← he,segment_iff hc] at h₁ h₂ ⊢
  obtain ⟨p,rfl⟩ := h₁
  obtain ⟨q,rfl⟩ := h₂
  obtain ⟨s,hs,_⟩ := p.join q hc.continuousAt
  exact ⟨s,hs⟩

theorem Segment.unique (hf : ContDiff ℝ 1 f) (h₁ : Segment f h a b) (h₂ : Segment f h a c) :
    b = c := by
  obtain ⟨hh,g,hg,rfl,h₁⟩ := h₁
  obtain ⟨_,k,hk,rfl,h₂⟩ := h₂
  have cg : ContinuousOn g (Icc 0 h) := fun _ ht => (h₁ _ ht).continuousWithinAt
  have ck : ContinuousOn k (Icc 0 h) := fun _ ht => (h₂ _ ht).continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn cg).union
    (isCompact_Icc.image_of_continuousOn ck)
  obtain ⟨K,hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  have hr (t : ℝ) (ht : t ∈ Ico 0 h) : Icc 0 h ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  have h₃ := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => (g '' Icc 0 h) ∪ (k '' Icc 0 h)) (fun _ _ => hK) cg
    (fun t ht => (h₁ _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hr t ht))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) ck
    (fun t ht => (h₂ _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hr t ht))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hg.trans hk.symm)
  exact h₃ (right_mem_Icc.mpr hh.le)

end Switching.Physical
