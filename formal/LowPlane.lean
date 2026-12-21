module
public import MCSSStatementBase

public import LowAlternative
public import LowReturn
public import LowHull

@[expose] public section

/-! Proposition C.1 in product coordinates. The fourth piece covers the transverse direction. The fifth removes the empty word at the center. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

variable [Finite ι]

theorem guard_excludes (hV : Regular V) (h : STLC V) {a d : ℝ → ℝ} {H : ℝ}
    (G : Guard V a d H) : False := by
  obtain ⟨s,hs,h₁⟩ := tiny (G.obstruction hV)
  have hh : ∀ᶠ y in 𝓝 (0:ℝ), (0,y) ∈ all V s :=
    axis_lim.eventually (mem_interior_iff_mem_nhds.mp (h s hs))
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact h₁ _ hy he

theorem analytic_excursion (hV : Regular V) (h : STLC V) (hv : Axis V) : Dip V := by
  by_contra hn
  obtain ⟨a,d,H,G⟩ := no_dip_guard hn hV hv
  exact guard_excludes hV h G

theorem both_excursions (hV : Regular V) (h : STLC V) (hv : Axis V) :
    Dip V ∧ ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 0 ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < y r) ∧ Parametric V (fun r => (0,y r)) 3 := by
  obtain ⟨y,ha,hy,hn,hw⟩ := analytic_excursion (hV.push flipY) (h.push flipY) hv.flip_y
  exact ⟨analytic_excursion hV h hv,-y,ha.neg,by simp [hy],
    hn.mono fun _ h' => neg_pos.mpr h',by simpa using hw.unpush⟩

theorem lower_interval (hV : Regular V) (h : STLC V) (hv : Axis V) (hT : 0 < T) :
    ∀ᶠ y in 𝓝 (0:ℝ), y < 0 → Short V T 3 (0,y) :=
  (analytic_excursion hV h hv).interval hT

/-- Second proof. Fix the insertion time after fixing the horizon. -/
theorem lower_interval_fixed (hV : Regular V) (h : STLC V) (hv : Axis V) (hT : 0 < T) :
    ∀ᶠ y in 𝓝 (0:ℝ), y < 0 → Short V T 3 (0,y) := by
  by_contra hm
  obtain ⟨a,d,H,G⟩ := Missing.guard hm hT hV hv
  exact guard_excludes hV h G

theorem vertical (hV : Regular V) (h : STLC V) (hv : Axis V) (hT : 0 < T) :
    ∀ᶠ y in 𝓝 (0:ℝ), Short V T 3 (0,y) := by
  apply both_sides (P := fun y => Short V T 3 (0,y)) (Short.zero hT) (lower_interval hV h hv hT)
  have hh := lower_interval (hV.push flipY) (h.push flipY) hv.flip_y hT
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [ht.eventually hh] with y hy hp
  simpa using (hy (neg_neg_of_pos hp)).unpush

omit [Finite ι] in
lemma extend_axis (hh : ∀ᶠ y in 𝓝 (0:ℝ), Short V (T/2) 3 (0,y))
    (B : Rect (V i)) (hT : 0 < T) :
    ∀ᶠ q in 𝓝 (0:Plane), 0 < q.1*(V i 0).1 → Short V T 4 q := by
  filter_upwards [B.height_lim.eventually hh,B.forward (half_pos hT)] with q hv hf hp
  obtain ⟨s,hs⟩ := hf hp
  simpa only [add_halves] using hv.add' s hs

theorem four_pieces (hV : Regular V) (h : STLC V) (hv : Axis V) (hT : 0 < T) :
    ∀ᶠ q in 𝓝 (0:Plane), Short V T 4 q := by
  have hh := vertical hV h hv (half_pos hT)
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hv
  obtain ⟨A⟩ := rect_exists (hV i) hi.along
  obtain ⟨B⟩ := rect_exists (hV j) hj.along
  filter_upwards [snd_lim.eventually hh,extend_axis hh A hT,extend_axis hh B hT]
    with q he h₁ h₂
  rcases lt_trichotomy q.1 0 with hn|hz|hp
  · exact h₂ (mul_pos_of_neg_of_neg hn hj.1)
  · rw [show ((0,q.2):Plane) = q from Prod.ext hz.symm rfl] at he
    exact he.mono (half_lt_self hT).le (by decide)
  exact h₁ (mul_pos hp hi.1)

theorem axis_five (hV : Regular V) (h : STLC V) (hv : Axis V) : Covers V 5 := by
  intro T hT
  obtain ⟨i,_⟩ := hv.1
  exact positive_cover hV i hT (four_pieces hV h hv (half_pos hT))

omit [Finite ι] in
theorem nonempty_labels {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Fields ι E} (h : STLC F) : Nonempty ι := by
  obtain ⟨w,hl,_⟩ := interior_subset (h 1 zero_lt_one)
  cases w with
  | nil => simp [Trip.len] at hl
  | cons i _ _ => exact ⟨i⟩

omit [Finite ι] in
theorem plane [Fintype ι] (hV : Regular V) (h : STLC V) :
    Covers V (max 5 (Fintype.card ι)) := by
  have := nonempty_labels h
  rcases h.plane_cases hV with hs|⟨e,hv,_⟩
  · exact ((spans_iff.mpr hs).plane_cover hV).mono (le_max_right _ _)
  exact (axis_five (hV.push e) (h.push e) hv).unpush.mono (le_max_left _ _)

omit [Finite ι] in
theorem proposition_C1 [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2)
    (F : Fields ι E) (hF : ∀ i, AnalyticAt ℝ (F i) 0)
    (hs : ∀ T, 0 < T → (0:E) ∈ interior (all F T)) :
    ∀ T, 0 < T → (0:E) ∈ interior (reachable F T (max 5 (Fintype.card ι))) := by
  change Regular F at hF
  change STLC F at hs
  rcases hn with hn|hn
  · let e : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hn)
    exact (line (hF.push e) (hs.push e)).unpush.mono (le_trans (by decide : 2 ≤ 5)
      (le_max_left _ _))
  let e : E ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,Module.finrank_prod,hn])
  exact (plane (hF.push e) (hs.push e)).unpush

end Switching.Low

