module
public import MCSSStatementBase

public import PhysicalCounter
public import PhysicalTranslations

@[expose] public section

/-! Minimality in the finite-family problem. A single smooth mode
cannot be STLC. A finite family of translations has a fixed budget
whenever it is STLC. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

theorem one_segment (hf : Continuous f) (hne : w ≠ [])
    (hw : Path (fun _ : ι => f) w a b) : Segment f (duration w) a b := by
  induction w generalizing a with
  | nil => contradiction
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨c,hs,h⟩ := hw
    rcases eq_or_ne w [] with rfl|h'
    · change c = b at h
      simpa [duration,h] using hs
    · exact hs.join hf (ih h' h)

theorem nonzero_coordinate (ha : a ≠ 0) : ∃ π : State →L[ℝ] ℝ, π a ≠ 0 := by
  by_contra! h
  exact ha (Prod.ext (h px) (Prod.ext (h py) (h pz)))

theorem no_return (hf : Continuous f) (hn : f 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, h ≤ δ → ¬ Segment f h 0 0 := by
  obtain ⟨π,hπ⟩ := nonzero_coordinate hn
  have h₀ : ∀ᶠ q in 𝓝 (0:State), π (f q) ≠ 0 :=
    (π.continuous.comp hf).continuousAt.eventually_ne hπ
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h₀
  let F : Pair := fun _ => f
  have he : act F 1 = f := funext fun q => act_right F q
  obtain ⟨δ,hδ,h⟩ := short_stays (F := F) (fun _ => hf.continuousAt) hr
  refine ⟨δ,hδ,?_⟩
  intro s hs hp
  rw [← he,segment_iff (he.symm ▸ hf)] at hp
  obtain ⟨v,rfl⟩ := hp
  have hh := h (C := PC) (fun h => h) (v.trip right_pc) (by simpa using hδ.le)
    (by simpa using hs)
  rw [Leg.trip,Trip.On] at hh
  obtain ⟨t,ht,ht'⟩ := mvt v.pos (π.continuous.comp_continuousOn v.cont)
    (d := fun t => π (act F 1 (v.g t))) (fun t ht => π.hasFDerivAt.comp_hasDerivAt t (v.ode t ht))
  simp only [Function.comp_apply,v.start,v.finish,he,sub_self,sub_zero] at ht'
  exact hb (mem_closedBall_zero_iff.mpr (hh.1 t (Ioo_subset_Icc_self ht)))
    ((mul_eq_zero.mp ht'.symm).resolve_right v.pos.ne')

theorem one_mode (ι : Type) (hf : ContDiff ℝ 1 f) :
    ¬ controllable (fun _ : ι => f) := by
  intro h
  by_cases hn : f 0 = 0
  · obtain ⟨z,hz,hz'⟩ := interior_axis (h 1 one_pos)
    obtain ⟨_,w,hne,_,_,hw⟩ := mem_iUnion.mp hz'
    have hs := one_segment hf.continuous hne hw
    have hc : Segment f (duration w) 0 0 := by
      refine ⟨hs.1,fun _ => 0,rfl,rfl,?_⟩
      intro t _
      rw [hn]
      exact (hasDerivAt_const t (0 : State)).hasDerivWithinAt
    exact hz.ne (congrArg (fun q : State => q.2.2) (hs.unique hf hc))
  obtain ⟨δ,hδ,hb⟩ := no_return hf.continuous hn
  obtain ⟨_,w,hne,_,ht,hw⟩ := mem_iUnion.mp (interior_subset (h δ hδ))
  exact hb _ ht.le (one_segment hf.continuous hne hw)

theorem at_least_two [Fintype ι] (hv : ∀ j, ContDiff ℝ 1 (V j)) (h : controllable V) :
    2 ≤ Fintype.card ι := by
  obtain ⟨_,w,hne,_,_,_⟩ := mem_iUnion.mp (interior_subset (h 1 one_pos))
  cases w with
  | nil => contradiction
  | cons p w =>
    by_contra! hn
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have he : V = fun _ => V p.1 := funext fun j => congrArg V (Subsingleton.elim j p.1)
    exact one_mode ι (hv p.1) (by rwa [← he])

theorem affine_minimal :
    Fintype.card Bool = 2 ∧ Genuine Affine.fields ∧
    (∀ (j : Bool) (q r : State) (s : ℝ), Affine.fields j ((1-s) • q+s • r) =
      (1-s) • Affine.fields j q+s • Affine.fields j r) ∧
    (∀ j, Affine.fields j 0 ≠ Affine.fields j (1,0,0)) ∧
    (∀ {ι : Type} [Fintype ι] (V : ι → State → State),
      (∀ j, ContDiff ℝ 1 (V j)) → controllable V → 2 ≤ Fintype.card ι) ∧
    (∀ {ι : Type} [Fintype ι] (d : ι → State), controllable (Translations.fields d) →
      uniform (Translations.fields d)) := by
  refine ⟨by decide,affine.1,Affine.affine,?_,fun _ => at_least_two,
    fun d => Translations.uniform_of_controllable d⟩
  intro j
  cases j <;> norm_num [Affine.fields]

end Switching.Physical
