module
public import MCSSStatementBase

public import LowLeading
public import LowTests
public import LowBarrier

@[expose] public section

/-! If no analytic three-piece downward excursion exists, each stationary field obeys the residual bound of Appendix C. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


lemma no_dip_gap (h : ¬Dip V) (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), d r ≤ a r := by
  rcases germ_sign (ha.reg.sub hd.reg) with he|he
  · exact he.mono fun _ hh => sub_nonneg.mp hh
  exact False.elim (h (dip_direct hi ha hj hd (he.mono fun _ hh => sub_neg.mp hh)))

theorem no_dip_stationary (h : ¬Dip V)
    (hi : Out (V i)) (ha : Orbit (V i) a)
    (hj : Inward (V j)) (hd : Orbit (V j) d) (hf : AnalyticAt ℝ (V l) 0) (hz : V l 0 = 0) :
    ∃ H > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), -H*(a u-d u) ≤ residual (V l) a u := by
  have hg := no_dip_gap h hi ha hj hd
  by_cases h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ residual (V l) a u
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [hg,h₀] with u hu hh
    linarith
  obtain ⟨k,b,hb,hb₀,he⟩ := negative_lead (residual_reg hf ha.toFlat) h₀
  let B := -b 0
  have hB : 0 < B := neg_pos.mpr hb₀
  have hb' : Tendsto (fun u => residual (V l) a u/u^k) (𝓝[>] 0) (𝓝 (-B)) := by
    rw [show -B=b 0 by simp [B]]
    exact leading_limit hb he
  by_cases hz' : ∀ᶠ u in 𝓝 (0:ℝ), (a-d) u = 0
  · have hd' := hz'.mono fun u he => (sub_eq_zero : a u - d u = 0 ↔ a u = d u).mp (by simpa only [Pi.sub_apply] using he)
    exact False.elim (h (dip_insert hi ha hj hd hf hz analyticAt_id rfl tendsto_id
      (insert_coincident hf hz ha.toFlat hB hb' hd')))
  obtain ⟨n,A,hA,hd'⟩ := positive_lead (ha.reg.sub hd.reg)
    (hg.mono fun _ hu => sub_nonneg.mpr hu) hz'
  rcases lt_or_ge k n with hk|hk
  · let c := (A+1)/B
    have hc : 0 < c := by unfold c; positivity
    have hc' : A < c*B := by unfold c; rw [div_mul_cancel₀ _ hB.ne']; linarith
    obtain ⟨hσ,hσ₀,hσ'⟩ := monomial_time hc (Nat.sub_pos_of_lt hk)
    exact False.elim (h (dip_insert hi ha hj hd hf hz hσ hσ₀ hσ'
      (insert_below hf hz ha.toFlat hk hc hc' hb' hd')))
  exact compare_orders hA hB hk hd' hb'

lemma no_dip_vertical (h : ¬Dip V) (hV : Regular V) (hv : Axis V) (i : ι) :
    0 ≤ (V i 0).2 :=
  le_of_not_gt fun hn => h (dip_vertical hV hv hn)

theorem no_dip_side [Finite ι] (h : ¬Dip V) (hV : Regular V) (hv : Axis V) :
    ∃ a d, Side V a d :=
  select_side hV hv (no_dip_vertical h hV hv) (no_dip_gap h) (no_dip_stationary h)

theorem no_dip_guard [Finite ι] (h : ¬Dip V) (hV : Regular V) (hv : Axis V) :
    ∃ a d H, Guard V a d H :=
  guard_sides hV (no_dip_vertical h hV hv) (no_dip_side h hV hv)
    (no_dip_side (fun he => h he.unflip) (hV.push flipX) hv.flip_x)

end Switching.Low

