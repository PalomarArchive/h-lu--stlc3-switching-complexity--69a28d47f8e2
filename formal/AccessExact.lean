module
public import MCSSStatementBase

public import Accessible
public import LowReverse

@[expose] public section

/-! An open patch of reversed words turns approximation into
exact reachability with arbitrarily small time to spare. This step
does not supply or require a uniform switch count. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

theorem reverse_finish {S : ℝ} (h : x ∈ all V S) (hr : x ∈ travel (-V) q (T-S)) :
    q ∈ all V T := by
  obtain ⟨w,hw,ht⟩ := h
  obtain ⟨u,_,hu⟩ := hr
  have hr' := u.reverse
  rw [neg_neg] at hr'
  obtain ⟨v,_,hv⟩ := hr'
  obtain ⟨z,hz,hz'⟩ := w.append v
  exact ⟨z,by omega,by linarith only [ht,hu,hv,hz']⟩

theorem exact_near [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι] (hV : Regular V)
    (hr : ∀ᶠ x in 𝓝 0, FullRank V x) :
    ∀ᶠ q in 𝓝 (0:E), ∀ S T : ℝ, S < T → ∀ D : Set E,
      D ⊆ closure (all V S) → q ∈ interior D → q ∈ all V T := by
  have hv : Regular (-V) := fun i => (hV i).neg
  filter_upwards [local_access hv (hr.mono fun _ h => h.reversed)] with q hh S T hs D hd hq
  obtain ⟨x,hx⟩ := hh _ (sub_pos.mpr hs) D (mem_interior_iff_mem_nhds.mp hq)
  have hc := hd (interior_subset hx).1
  obtain ⟨y,hy,h⟩ := _root_.mem_closure_iff.mp hc _ isOpen_interior hx
  exact reverse_finish h (interior_subset hy).2

theorem interior_transfer [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]
    (hV : Regular V) (hr : ∀ᶠ x in 𝓝 0, FullRank V x)
    {S : ℝ} (hT : S < T) {D : Set E} (hd : D ⊆ closure (all V S))
    (h₀ : (0:E) ∈ interior D) : (0:E) ∈ interior (all V T) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [exact_near hV hr,isOpen_interior.mem_nhds h₀] with q hq hq'
  exact hq S T hT D hd hq'

end Switching.Access
