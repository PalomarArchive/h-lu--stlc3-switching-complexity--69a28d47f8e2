module
public import MCSSStatementBase

public import LowAxis

@[expose] public section

/-! The cone in Appendix C consists of all nonnegative linear combinations. A pointed cone is separated strictly on its nonzero generators. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] {V : Fields ι E} {a b : E} {t : ℝ}

def velocityCone (V : Fields ι E) : Set E :=
  {x | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • V i 0 = x}

lemma generator (V : Fields ι E) (i : ι) : V i 0 ∈ velocityCone V := by
  classical
  exact ⟨fun j => if j = i then 1 else 0,
    fun j => by dsimp; split <;> norm_num,by simp [ite_smul]⟩

lemma cone_add (ha : a ∈ velocityCone V) (hb : b ∈ velocityCone V) :
    a+b ∈ velocityCone V := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u+v,fun i => add_nonneg (hu i) (hv i),by simp [add_smul,Finset.sum_add_distrib]⟩

lemma cone_smul (ht : 0 ≤ t) (ha : a ∈ velocityCone V) : t • a ∈ velocityCone V := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨t • u,fun i => mul_nonneg ht (hu i),by simp [Finset.smul_sum,smul_smul]⟩

lemma cone_sign (L : E →L[ℝ] ℝ) (h : ∀ i, 0 ≤ L (V i 0)) (ha : a ∈ velocityCone V) :
    0 ≤ L a := by
  obtain ⟨u,hu,rfl⟩ := ha
  rw [map_sum]
  exact Finset.sum_nonneg fun i _ => by rw [map_smul]; exact mul_nonneg (hu i) (h i)

theorem spans_iff [FiniteDimensional ℝ E] :
    Spans V ↔ velocityCone V = univ := by
  constructor
  · intro h
    let A : (ι → ℝ) →L[ℝ] E :=
      ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (V i 0)
    have hA (a : ι → ℝ) : A a = ∑ i, a i • V i 0 := by
      unfold A
      rw [sum_apply]
      rfl
    obtain ⟨hr,a,ha,he⟩ := balance h A hA
    apply eq_univ_of_forall
    intro v
    obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp hr v
    have ht : ∀ᶠ t : ℝ in atTop, ∀ i, -u i / a i < t :=
      eventually_all.mpr fun i => eventually_gt_atTop _
    obtain ⟨t,ht⟩ := ht.exists
    refine ⟨u + t • a,fun i => ?_,?_⟩
    · have hl := (div_lt_iff₀ (ha i)).mp (ht i)
      change 0 ≤ u i + t * a i
      linarith
    rw [← hA,map_add,map_smul,he,smul_zero,add_zero]
    exact hu
  intro h L hn
  by_contra! he
  have hh (v : E) : 0 ≤ L v := cone_sign L he (by rw [h]; trivial)
  exact hn (ContinuousLinearMap.ext fun x =>
    le_antisymm (by simpa using hh (-x)) (hh x))

def Pointed (V : Fields ι E) : Prop :=
  ∀ x ∈ velocityCone V, -x ∈ velocityCone V → x = 0

lemma Pointed.convex (h : Pointed V) : Convex ℝ (velocityCone V \ {0}) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  have h₁ := cone_smul ha hx
  have h₂ := cone_smul hb hy
  refine ⟨cone_add h₁ h₂,?_⟩
  change a • x + b • y ≠ 0
  intro he
  have hz := h _ h₁ ((neg_eq_of_add_eq_zero_right he).symm ▸ h₂)
  have hz' : b • y = 0 := by rwa [hz,zero_add] at he
  have h₃ := (smul_eq_zero.mp hz).resolve_right hx'
  have h₄ := (smul_eq_zero.mp hz').resolve_right hy'
  linarith

theorem Pointed.separate [Nontrivial E] (h : Pointed V) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ ∀ i, V i 0 ≠ 0 → 0 < L (V i 0) := by
  by_cases he : ∃ i, V i 0 ≠ 0
  · let S := range (fun i => V i 0) \ {(0:E)}
    have hf : S.Finite := (finite_range (fun i => V i 0)).sdiff
    have hz : (0:E) ∉ convexHull ℝ S := by
      have hsub : S ⊆ velocityCone V \ {0} := by
        rintro _ ⟨⟨i,rfl⟩,hne⟩
        exact ⟨generator V i,hne⟩
      exact fun ha => (convexHull_min hsub h.convex ha).2 rfl
    obtain ⟨L,u,h₀,hL⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ S) (hf.isCompact_convexHull ℝ).isClosed hz
    rw [map_zero] at h₀
    have hp (i) (hi : V i 0 ≠ 0) := h₀.trans (hL _ (subset_convexHull ℝ S
      (show V i 0 ∈ S from ⟨⟨i,rfl⟩,hi⟩)))
    obtain ⟨i,hi⟩ := he
    exact ⟨L,fun h' => by simpa [h'] using hp i hi,hp⟩
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_point hx.symm
  exact ⟨L,fun h' => by simp [h'] at hL,fun i hi => False.elim (he ⟨i,hi⟩)⟩

theorem STLC.line_in_cone [Nontrivial E] [CompleteSpace E] (h : STLC V) (hV : Regular V) :
    ∃ v : E, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ velocityCone V := by
  have hn : ¬Pointed V := by
    intro hp
    obtain ⟨L,hL,hg⟩ := hp.separate
    exact h.not_pointed hV L hL hg
  unfold Pointed at hn
  push Not at hn
  obtain ⟨v,hv,hh,hv'⟩ := hn
  refine ⟨v,hv',fun t => ?_⟩
  rcases le_total 0 t with ht|ht
  · exact cone_smul ht hv
  simpa using cone_smul (neg_nonneg.mpr ht) hh

section
variable {W : Fields ι Plane}

lemma Axis.horizontal (h : Axis W) (x : ℝ) : (x,0) ∈ velocityCone W := by
  rcases le_total 0 x with hx|hx
  · obtain ⟨i,hi,he⟩ := h.1
    have hh := cone_smul (div_nonneg hx hi.le) (generator W i)
    rwa [show (x/(W i 0).1) • W i 0 = (x,0) by
      exact Prod.ext (div_mul_cancel₀ x hi.ne') (by simp [he])] at hh
  obtain ⟨i,hi,he⟩ := h.2
  have hh := cone_smul (div_nonneg_of_nonpos hx hi.le) (generator W i)
  rwa [show (x/(W i 0).1) • W i 0 = (x,0) by
    exact Prod.ext (div_mul_cancel₀ x hi.ne) (by simp [he])] at hh

theorem Axis.cone (h : Axis W) (hy : ∀ i, 0 ≤ (W i 0).2) :
    velocityCone W = {p | p.2 = 0} ∨ velocityCone W = {p | 0 ≤ p.2} := by
  by_cases hp : ∃ i, 0 < (W i 0).2
  · obtain ⟨i,hi⟩ := hp
    right
    ext p
    refine ⟨fun hh => cone_sign (ContinuousLinearMap.snd ℝ ℝ ℝ) hy hh,fun he => ?_⟩
    let r := p.2 / (W i 0).2
    have hh := cone_add (h.horizontal (p.1-r*(W i 0).1))
      (cone_smul (div_nonneg (show 0 ≤ p.2 from he) hi.le) (generator W i))
    have heq : (p.1-r*(W i 0).1,(0:ℝ)) + r • W i 0 = p := by
      ext <;> simp [r,div_mul_cancel₀ _ hi.ne']
    exact heq ▸ hh
  left
  ext p
  constructor
  · intro h₀
    have hh := cone_sign (ContinuousLinearMap.snd ℝ ℝ ℝ) hy h₀
    have hh' := cone_sign (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun i => neg_nonneg.mpr (not_lt.mp fun h' => hp ⟨i,h'⟩)) h₀
    exact le_antisymm (neg_nonneg.mp hh') hh
  intro hp'
  exact (show (p.1,0) = p from Prod.ext rfl (Eq.symm hp')) ▸ h.horizontal p.1

theorem STLC.plane_cases (h : STLC W) (hV : Regular W) :
    velocityCone W = univ ∨ ∃ e : Plane ≃L[ℝ] Plane,
      Axis (Low.push e W) ∧ (velocityCone (Low.push e W) = {p | p.2 = 0} ∨
        velocityCone (Low.push e W) = {p | 0 ≤ p.2}) := by
  by_cases hs : Spans W
  · exact Or.inl (spans_iff.mp hs)
  obtain ⟨e,he⟩ := no_span hs
  have hv := both_horizontal (hV.push e) (h.push e) he
  exact Or.inr ⟨e,hv,hv.cone he⟩

end

end Switching.Low

