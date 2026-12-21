module
public import MCSSStatementBase

public import LowFamilies

@[expose] public section

/-! Analytic times of intersection with the vertical axis. At zero displacement omit the last piece. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


variable {q : ℝ → Plane}

lemma Rect.time_reg (R : Rect f) : AnalyticAt ℝ R.time 0 :=
  ((analytic_fst _).comp R.reg).div_const

lemma Rect.time_zero (R : Rect f) : R.time 0 = 0 := by simp [time,R.zero]

lemma Rect.go (R : Rect f) : ∀ᶠ p in 𝓝 (0:Plane), 0 < p.1*(f 0).1 →
    Segment f (R.time p) (0,R.height p) p := by
  have ht := R.time_lim.prodMk_nhds (axis_lim.comp R.height_lim)
  filter_upwards [R.sign,R.right,ht.eventually (flow_forward R.hf)] with p hs he ha hp
  have hpos : 0 < R.time p := by
    rcases mul_pos_iff.mp hp with h|h
    · exact div_pos (hs.1.mpr h.1) h.2
    exact div_pos_of_neg_of_neg (hs.2.mpr h.1) h.2
  have hd : ∃ s : Arc f (0,R.height p) (chart f (R.coord p)), s.h = R.time p := ha hpos
  rw [he] at hd
  exact hd.elim fun s h => s.seg h

lemma Rect.hit (R : Rect f) : ∀ᶠ p in 𝓝 (0:Plane), p.1*(f 0).1 < 0 →
    Segment f (-R.time p) p (0,R.height p) := by
  have ht := R.time_lim.prodMk_nhds (axis_lim.comp R.height_lim)
  filter_upwards [R.sign,R.right,ht.eventually (flow_back R.hf)] with p hs he ha hp
  have hneg : R.time p < 0 := by
    rcases mul_neg_iff.mp hp with h|h
    · exact div_neg_of_pos_of_neg (hs.1.mpr h.1) h.2
    exact div_neg_of_neg_of_pos (hs.2.mpr h.1) h.2
  have hd : ∃ s : Arc f (chart f (R.coord p)) (0,R.height p), s.h = -R.time p := ha hneg
  rw [he] at hd
  exact hd.elim fun s h => s.seg h

lemma Orbit.starting (h : Orbit (V i) a) (hi : Out (V i)) :
    Parametric V (fun r => (r,a r)) 1 := by
  obtain ⟨R,hR⟩ := h.returns
  have ha : AnalyticAt ℝ (fun x => (x,a x)) 0 := analyticAt_id.prod h.reg
  have h₀ : ((0,a 0):Plane) = 0 := Prod.ext rfl h.zero
  apply Parametric.one (i := i) (R.time_reg.comp_of_eq ha h₀)
    (by rw [Function.comp_apply,h₀,R.time_zero])
  filter_upwards [pos_right,small (h.lim.eventually hR),small (h.lim.eventually R.go)]
    with r hr hh hg
  have h' := hg (mul_pos hr hi.1)
  rw [hh.2.mpr rfl] at h'
  exact h'

lemma Parametric.to_axis (h : Parametric V q 2) (R : Rect (V j))
    (ha : AnalyticAt ℝ q 0) (h₀ : q 0 = 0)
    (hx : ∀ᶠ r in 𝓝[>] (0:ℝ), (q r).1*(V j 0).1 ≤ 0) :
    Parametric V (fun r => (0,R.height (q r))) 3 := by
  have hq := lim_zero ha.continuousAt h₀
  rcases germ_sign (((analytic_fst _).comp ha).mul (analyticAt_const (v := (V j 0).1))) with
    hpos|hneg
  · apply h.mono (by decide)
    filter_upwards [hx,hpos,small ((snd_lim.comp hq).eventually R.axis)] with r hh hp he
    have heq := (mul_eq_zero.mp (hh.antisymm hp)).resolve_right R.along.1
    have hq' : ((0,(q r).2):Plane) = q r := Prod.ext heq.symm rfl
    change R.coord (0,(q r).2) = (0,(q r).2) at he
    rw [hq'] at he
    simpa [Rect.height,he] using hq'.symm
  apply h.more (i := j) (R.time_reg.comp_of_eq ha h₀).neg
    (by simp [h₀,R.time_zero])
  filter_upwards [hneg,small (hq.eventually R.hit)] with r hs hh
  exact hh hs

def Dip (V : Fields ι Plane) : Prop :=
  ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 0 ∧ (∀ᶠ r in 𝓝[>] (0:ℝ), y r < 0) ∧
    Parametric V (fun r => (0,y r)) 3

lemma Dip.interval (h : Dip V) (hT : 0 < T) :
    ∀ᶠ y in 𝓝 (0:ℝ), y < 0 → Short V T 3 (0,y) := by
  obtain ⟨y,ha,h₀,hn,hv⟩ := h
  exact lower_range (P := fun x => Short V T 3 (0,x)) h₀
    (ha.eventually_analyticAt.mono fun _ he => he.continuousAt) (hv.short hT) hn.frequently

lemma Dip.unflip (h : Dip (push flipX V)) : Dip V := by
  obtain ⟨y,ha,h₀,hn,hv⟩ := h
  exact ⟨y,ha,h₀,hn,by simpa using hv.unpush⟩

end Switching.Low

