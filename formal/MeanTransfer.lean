module
public import MCSSStatementBase

public import MeanApproximation
public import AccessExact

@[expose] public section

/-! Two formulations of convexification. Every approximation uses
exactly the given physical time. Exact interior reachability uses an
arbitrarily small strictly positive extra time. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

theorem measurable_approx [CompleteSpace E] (hv : ∀ i, Continuous (V i)) (hV : Regular V) :
    ∀ᶠ S in 𝓝[>] (0:ℝ), measurableEnds V S ⊆ closure (exactTime V S) := by
  obtain ⟨r,M,K,hw⟩ := window hV
  filter_upwards [hw,pos_right] with S h hs q hq
  obtain ⟨x,hx,h₀,rfl⟩ := measurable_run hv hs.le hq
  exact h.approx hx h₀ hs

theorem mix_approx [CompleteSpace E] (hV : Regular V) :
    ∀ᶠ S in 𝓝[>] (0:ℝ), exactTime (mix V) S ⊆ closure (exactTime V S) := by
  obtain ⟨r,M,K,hw⟩ := window hV
  filter_upwards [hw,pos_right] with S h hs q hq
  obtain ⟨w,_,rfl⟩ := hq
  obtain ⟨x,hx,h₀,he⟩ := trip_run w
  have hu := h.approx hx h₀ hs
  rwa [he] at hu

theorem exact_sub (hst : S < T) : exactTime V S ⊆ all V T := by
  rintro q ⟨w,hl,ht⟩
  exact ⟨w,hl,ht.trans_lt hst⟩

lemma sooner {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, P t) :
    ∀ᶠ S in 𝓝[>] (0:ℝ), ∀ t, 0 < t → t ≤ S → P t := by
  obtain ⟨δ,hd,he⟩ := Low.nr (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Two.small_lt hd] with S hs t ht hl
  exact he _ (by rw [Real.norm_of_nonneg ht.le]; exact hl.trans hs.le) ht

theorem mixed_closure [CompleteSpace E] (hV : Regular V) :
    ∀ᶠ S in 𝓝[>] (0:ℝ), all (mix V) S ⊆ closure (all V S) := by
  filter_upwards [sooner (mix_approx hV)] with S hS q hq
  obtain ⟨w,hl,ht⟩ := hq
  exact closure_mono (exact_sub ht) (hS _ (w.positive hl) ht.le ⟨w,hl,rfl⟩)

variable [FiniteDimensional ℝ E]

theorem interior_closure (hV : Regular V) (hr : ∀ᶠ x in 𝓝 0, Access.FullRank V x) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ S : ℝ, S < T → interior (closure (all V S)) ⊆ all V T := by
  obtain ⟨r,hr',hh⟩ := Low.nr (Access.exact_near hV hr)
  have hl := hV.locality (closedBall_mem_nhds (0:E) hr')
  filter_upwards [hl] with T ht S hs q hq
  have hb : all V S ⊆ closedBall (0:E) r := by
    rintro x ⟨w,_,he⟩
    exact Trip.On.last (ht _ w (he.trans hs))
  have hn := closure_minimal hb isClosed_closedBall (interior_subset hq)
  exact hh _ (mem_closedBall_zero_iff.mp hn) _ _ hs _ Subset.rfl hq

theorem mixed_interior (hV : Regular V) (hr : ∀ᶠ x in 𝓝 0, Access.FullRank V x) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ S : ℝ, 0 < S → S < T →
      interior (all (mix V) S) ⊆ all V T := by
  filter_upwards [interior_closure hV hr,sooner (mixed_closure hV)] with T hh hc S hs ht
  exact (interior_mono (hc _ hs ht.le)).trans (hh S ht)

theorem measurable_interior (hv : ∀ i, Continuous (V i)) (hV : Regular V)
    (hr : ∀ᶠ x in 𝓝 0, Access.FullRank V x) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ S : ℝ, 0 < S → S < T →
      interior (measurableEnds V S) ⊆ all V T := by
  filter_upwards [interior_closure hV hr,sooner (measurable_approx hv hV)] with T hh hc S hs ht
  obtain ⟨s,h₁,h₂⟩ := exists_between ht
  exact (interior_mono ((hc _ hs ht.le).trans (closure_mono (exact_sub h₁)))).trans (hh s h₂)

end Switching.Relax
