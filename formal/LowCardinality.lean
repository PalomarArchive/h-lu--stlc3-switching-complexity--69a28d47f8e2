module
public import MCSSStatementBase

public import LowConvention

@[expose] public section

/-! Field germs and cardinality in Proposition C.1. Repeated labels for the same field do not increase the required number of pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {W : Fields κ E} {a b : E} {T : ℝ} {k : ℕ}

lemma Trip.relabel {P : E → Prop} (w : Trip V a b) (hw : w.On P)
    (ρ : ι → κ) (he : ∀ x, P x → ∀ i, V i x = W (ρ i) x) :
    ∃ v : Trip W a b, v.len = w.len ∧ v.time = w.time := by
  induction w with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons i s w ih =>
    obtain ⟨v,hl,ht⟩ := ih hw.2
    have h : ∀ t ∈ Icc 0 s.h, HasDerivWithinAt s.g
        (W (ρ i) (s.g t)) (Icc 0 s.h) t := by
      intro t ht
      rw [← he _ (hw.1 _ ht)]
      exact s.ode _ ht
    let l : Arc (W (ρ i)) _ _ := ⟨s.h,s.pos,s.g,s.start,s.finish,h⟩
    exact ⟨.cons (ρ i) l v,by simp [len,hl],by simp [time,l,ht]⟩

theorem short_relabel [Finite ι] (hV : Regular V) (ρ : ι → κ)
    (he : ∀ i, V i =ᶠ[𝓝 0] W (ρ i)) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ k, reachable V T k ⊆ reachable W T k := by
  have hh : ∀ᶠ x in 𝓝 0, ∀ i, V i x = W (ρ i) x := eventually_all.mpr he
  filter_upwards [hV.locality hh] with t ht k b h
  obtain ⟨w,hp,hl,hw⟩ := h
  obtain ⟨v,hv,he⟩ := w.relabel (ht b w hw) ρ fun _ h => h
  exact ⟨v,by rwa [hv],hv.trans_le hl,he.trans_lt hw⟩

theorem same_germs [Finite ι] {U : Fields ι E} (hV : Regular V)
    (h : ∀ i, V i =ᶠ[𝓝 0] U i) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), (∀ k, reachable V T k = reachable U T k) ∧ all V T = all U T := by
  have hU : Regular U := fun i => (hV i).congr (h i)
  filter_upwards [short_relabel (W := U) hV id h,short_relabel (W := V) hU id
    (fun i => (h i).symm)] with T h₁ h₂
  have he (k) := Set.Subset.antisymm (h₁ k) (h₂ k)
  exact ⟨he,by simp only [all_iff,he]⟩

lemma Covers.relabel [Finite ι] (hc : Covers V k) (hV : Regular V) (ρ : ι → κ)
    (he : ∀ i, V i =ᶠ[𝓝 0] W (ρ i)) : Covers W k := by
  intro T hT
  obtain ⟨t,ht,h₀,hr⟩ := tiny ((small (gt_mem_nhds hT)).and (short_relabel hV ρ he))
  have hu : reachable W t k ⊆ reachable W T k := by
    rintro b ⟨w,hp,hl,hw⟩
    exact ⟨w,hp,hl,hw.trans h₀⟩
  exact interior_mono ((hr k).trans hu) (hc t ht)

lemma STLC.relabel [Finite ι] (hc : STLC V) (hV : Regular V) (ρ : ι → κ)
    (he : ∀ i, V i =ᶠ[𝓝 0] W (ρ i)) : STLC W := by
  intro T hT
  obtain ⟨t,ht,h₀,hr⟩ := tiny ((small (gt_mem_nhds hT)).and (short_relabel hV ρ he))
  have hu : all V t ⊆ all W T := by
    rintro b ⟨w,hp,hw⟩
    obtain ⟨v,hp',_,hv⟩ := hr w.len (show b ∈ reachable V t w.len from ⟨w,hp,le_rfl,hw⟩)
    exact ⟨v,hp',hv.trans h₀⟩
  exact interior_mono hu (hc t ht)

theorem C1_distinct [Finite ι] [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (hV : Regular V) (h : STLC V) : Covers V (max 5 (range V).ncard) := by
  classical
  let _ := (finite_range V).fintype
  let W : Fields (range V) E := fun i => i.1
  have hv : Regular W := by
    rintro ⟨_,i,rfl⟩
    exact hV i
  have hs : STLC W := h.relabel hV (rangeFactorization V) fun _ => .rfl
  have hc : Covers W (max 5 (Fintype.card (range V))) := proposition_C1 hn W hv hs
  have hρ := rangeFactorization_surjective (f := V)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  apply hc.relabel hv (Function.surjInv hρ)
  intro i
  exact EventuallyEq.of_eq (congrArg Subtype.val (Function.surjInv_eq hρ i).symm)

theorem C1_local [Finite ι] [FiniteDimensional ℝ E] [Nontrivial E]
    (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (hV : Regular V) (h : Punctured V) (ht : 0 < T) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ r > (0:ℝ), ∀ b ∈ ball (0:E) r, ∃ w : Trip V 0 b, 0 < w.len ∧
      w.len ≤ max 5 (range V).ncard ∧ 0 < w.time ∧ w.time < T ∧ w.On (· ∈ U) :=
  (C1_distinct hn hV (h.nonempty_words hV)).localized hV ht hU

end Switching.Low

