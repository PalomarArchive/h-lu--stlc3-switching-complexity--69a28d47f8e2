module
public import MCSSStatementBase

public import LowCrossing
public import LowLists

@[expose] public section

/-! One sequence of labels with analytic durations. Durations vanish at zero and each is strictly positive on the open parameter interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


variable {q q' : ℝ → Plane} {e : Plane ≃L[ℝ] Plane}

def atParameter (w : List (ι × (ℝ → ℝ))) (r : ℝ) : List (ι × ℝ) :=
  w.map fun p => (p.1,p.2 r)

def Parametric (V : Fields ι Plane) (q : ℝ → Plane) (k : ℕ) : Prop :=
  ∃ w : List (ι × (ℝ → ℝ)), w ≠ [] ∧ w.length ≤ k ∧
    (∀ p ∈ w, AnalyticAt ℝ p.2 0 ∧ p.2 0 = 0) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), Path V (atParameter w r) 0 (q r)

lemma family_time (w : List (ι × (ℝ → ℝ)))
    (h : ∀ p ∈ w, AnalyticAt ℝ p.2 0 ∧ p.2 0 = 0) :
    AnalyticAt ℝ (fun r => Physical.duration (atParameter w r)) 0 ∧
    Physical.duration (atParameter w 0) = 0 := by
  induction w with
  | nil => exact ⟨analyticAt_const,rfl⟩
  | cons p w ih =>
    obtain ⟨hp,hp'⟩ := h p List.mem_cons_self
    obtain ⟨hw,hw'⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨hp.add hw,by change p.2 0 + Physical.duration (atParameter w 0) = 0; rw [hp',hw',add_zero]⟩

lemma Parametric.positive (h : Parametric V q k) :
    ∃ w : List (ι × (ℝ → ℝ)), w ≠ [] ∧ w.length ≤ k ∧
      (∀ p ∈ w, AnalyticAt ℝ p.2 0 ∧ p.2 0 = 0) ∧
      Tendsto (fun r => Physical.duration (atParameter w r)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), Path V (atParameter w r) 0 (q r) ∧
        (∀ p ∈ atParameter w r, 0 < p.2) ∧ 0 < Physical.duration (atParameter w r) := by
  obtain ⟨w,hn,hl,ha,hw⟩ := h
  obtain ⟨ht,ht'⟩ := family_time w ha
  refine ⟨w,hn,hl,ha,(lim_zero ht.continuousAt ht').mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [hw] with r hr
  obtain ⟨v,hv,hv'⟩ := hr.trip
  refine ⟨hr,hr.positive,?_⟩
  rw [← hv']
  exact v.positive (by simpa [hv,atParameter] using List.length_pos_iff.mpr hn)

lemma Parametric.short (h : Parametric V q k) (ht : 0 < T) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Short V T k (q r) := by
  obtain ⟨w,_,hl,_,hh,he⟩ := h.positive
  filter_upwards [he,hh.eventually (gt_mem_nhds ht)] with r hr ht'
  obtain ⟨v,hv,hv'⟩ := hr.1.trip
  exact ⟨v,by simpa [hv,atParameter] using hl,hv'.trans_lt ht'⟩

lemma Parametric.one (ha : AnalyticAt ℝ σ 0) (h₀ : σ 0 = 0)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), Segment (V i) (σ r) 0 (q r)) :
    Parametric V q 1 := by
  refine ⟨[(i,σ)],by simp,le_rfl,?_,hs.mono fun _ he => ⟨_,he,rfl⟩⟩
  simpa using And.intro ha h₀

lemma Parametric.more (h : Parametric V q k) (ha : AnalyticAt ℝ σ 0) (h₀ : σ 0 = 0)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), Segment (V i) (σ r) (q r) (q' r)) :
    Parametric V q' (k+1) := by
  obtain ⟨w,_,hl,ht,hw⟩ := h
  refine ⟨w ++ [(i,σ)],by simp,by simpa using hl,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact ht _ hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨ha,h₀⟩
  filter_upwards [hw,hs] with r h₁ h₂
  rw [atParameter,List.map_append]
  exact h₁.append ⟨_,h₂,rfl⟩

lemma Parametric.mono (h : Parametric V q k) (hk : k ≤ n)
    (he : q =ᶠ[𝓝[>] 0] q') : Parametric V q' n := by
  obtain ⟨w,hn,hl,ht,hw⟩ := h
  exact ⟨w,hn,hl.trans hk,ht,(hw.and he).mono fun _ h => h.2 ▸ h.1⟩

lemma Path.unpush {w : List (ι × ℝ)} {a b : Plane} (h : Path (push e V) w a b) :
    Path V w (e.symm a) (e.symm b) := by
  induction w generalizing a with
  | nil => exact congrArg e.symm (show a=b from h)
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    obtain ⟨x,⟨ht,g,h₀,he,hg⟩,hw⟩ := h
    refine ⟨e.symm x,⟨ht,e.symm ∘ g,congrArg _ h₀,congrArg _ he,?_⟩,ih hw⟩
    intro t ht
    simpa [push,Function.comp_def] using
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ (hg t ht)

lemma Parametric.unpush (h : Parametric (push e V) q k) :
    Parametric V (fun r => e.symm (q r)) k := by
  obtain ⟨w,hn,hl,ht,hw⟩ := h
  exact ⟨w,hn,hl,ht,hw.mono fun _ hh => by simpa using hh.unpush⟩

end Switching.Low

