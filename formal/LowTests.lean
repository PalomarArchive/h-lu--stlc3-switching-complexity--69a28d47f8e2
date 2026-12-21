module
public import MCSSStatementBase

public import LowHitting

@[expose] public section

/-! The three constructive tests for arbitrarily short excursions below the origin, with analytic hitting times and fixed labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


lemma first_piece (hV : Regular V) (i : ι) : Parametric V (trace (V i)) 1 := by
  apply Parametric.one (i := i) analyticAt_id rfl
  have ht : Tendsto (fun t : ℝ => (t,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [pos_right,small (ht.eventually (flow_forward (hV i)))] with r hr he
  exact (he hr).elim fun s h => s.seg h

theorem dip_vertical (hV : Regular V) (hv : Axis V) (hn : (V i 0).2 < 0) : Dip V := by
  have hx := (analytic_fst _).comp (trace_reg (hV i))
  obtain ⟨⟨j,hj⟩,l,hl⟩ := hv
  have he : ∃ k, Along (V k) ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      (trace (V i) r).1 * (V k 0).1 ≤ 0 := by
    rcases germ_sign hx with h₁|h₁
    · exact ⟨l,hl.along,h₁.mono fun _ hg => mul_nonpos_of_nonneg_of_nonpos hg hl.1.le⟩
    exact ⟨j,hj.along,h₁.mono fun _ hg => (mul_neg_of_neg_of_pos hg hj.1).le⟩
  obtain ⟨k,hk,hh⟩ := he
  obtain ⟨R⟩ := rect_exists (hV k) hk
  have h₀ := trace_zero (hV i)
  have ha := trace_reg (hV i)
  have hd : HasDerivAt (fun t => R.height (trace (V i) t)) (V i 0).2 0 :=
    R.height_deriv.comp_hasDerivAt_of_eq _ (flow_initial (hV i)) (flow_zero (hV i)).symm
  have hw := (first_piece hV i).mono (by decide : 1 ≤ 2) (EventuallyEq.refl _ _)
  exact ⟨_,R.height_reg.comp_of_eq ha h₀,by simp [h₀,R.height_zero],
    neg_right hd (by simp [h₀,R.height_zero]) hn,hw.to_axis R ha h₀ hh⟩

lemma dip_below {q : ℝ → Plane} (hj : Inward (V j)) (hd : Orbit (V j) d)
    (ha : AnalyticAt ℝ q 0) (h₀ : q 0 = 0) (hw : Parametric V q 2)
    (hx : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < (q r).1)
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), (q r).2 < d (q r).1) :
    Dip V := by
  obtain ⟨R,hR⟩ := hd.returns
  refine ⟨_,R.height_reg.comp_of_eq ha h₀,by simp [h₀,R.height_zero],?_,
    hw.to_axis R ha h₀ (hx.mono fun _ hr => (mul_neg_of_pos_of_neg hr hj.1).le)⟩
  filter_upwards [hh,small ((lim_zero ha.continuousAt h₀).eventually hR)] with r h h'
  exact h'.1.mpr h

theorem dip_direct (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d)
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), a r < d r) :
    Dip V :=
  dip_below hj hd (q := fun r => (r,a r)) (analyticAt_id.prod ha.reg) (Prod.ext rfl ha.zero)
    ((ha.starting hi).mono (by decide) (EventuallyEq.refl _ _)) pos_right hh

theorem dip_insert (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d) (hf : AnalyticAt ℝ (V l) 0) (hz : V l 0 = 0)
    (hσ : AnalyticAt ℝ σ 0) (h₀ : σ 0 = 0) (hs : Tendsto σ (𝓝[>] 0) (𝓝[>] 0))
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), let q := insertFlow (V l) a (σ r) r; q.2 < d q.1) :
    Dip V := by
  let q := fun r => insertFlow (V l) a (σ r) r
  have hq : AnalyticAt ℝ q 0 := (insert_reg hf ha.toFlat).comp_of_eq (hσ.prod analyticAt_id)
    (Prod.ext h₀ rfl)
  have hq₀ : q 0 = 0 := by unfold q insertFlow; rw [h₀,ha.zero]; exact flow_zero hf
  have hx := tendsto_nhdsWithin_iff.mp ((moved_abscissa hf hz ha.toFlat).comp (paired_time hs))
  refine dip_below hj hd hq hq₀ ((ha.starting hi).more (i := l) hσ h₀ ?_) hx.2 hh
  have ht := tendsto_nhdsWithin_iff.mp hs
  have h := ht.1.prodMk_nhds (ha.lim.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.2,h.eventually (flow_forward hf)] with r hr hr'
  exact (hr' hr).elim fun s he => s.seg he

end Switching.Low

