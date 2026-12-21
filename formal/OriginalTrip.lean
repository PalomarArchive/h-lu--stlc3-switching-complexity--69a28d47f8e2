module
public import MCSSStatementBase

public import ClockLabels

@[expose] public section

/-! Uniform conversion of an actual negative-axis word.
The count is measured in the original alphabet even if redundant cuts are present. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric Physical Paper
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ} {i : Kind}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {ι : Type} {V : ι → State → State}

theorem original_trip [DecidableEq ι] (B : Coding V F i.allows)
    (hB : Function.Injective B.code) (hv : ∀ j, Continuous (V j))
    (hF : ∀ j, AnalyticAt ℝ (F j) 0)
    (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (w : List (ι × ℝ)) (z : ℝ),
      z < 0 → Path V w 0 (0,0,z) → Physical.duration w < T →
      ∃ v : Trip (centered M ψ) i.allows 0 (0,0,z),
        v.labels = (B.convertWord w).map Prod.fst ∧
        changes v.schedule = changes w ∧ q v.schedule = q (B.convertWord w) ∧
        0 < v.time ∧ v.time/2 ≤ T ∧ |v.time-Physical.duration w| ≤ K*(Physical.duration w)^2 := by
  obtain ⟨K,δ,hK,hδ,h⟩ := (N.center_clocks D hF).1
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp N.axis
  obtain ⟨d,hd,hs⟩ := short_stays (fun i => (hF i).continuousAt) hr
  refine ⟨K,hK,?_⟩
  filter_upwards [small_lt hδ,small_lt hd,small_mul K one_pos] with T h₁ h₂ h₃ w z hz hw ht
  obtain ⟨s,he⟩ := (B.path_iff hv).mp hw
  have hs' : s.time = Physical.duration w := by
    rw [← s.schedule_time,he,B.convertWord_time]
  have hl : s.time < T := hs'.trans_lt ht
  have hb := (hs i.pc s (by simpa using hd.le) (hl.trans h₂).le).right
  have hh : ‖z‖ ≤ r := by
    simpa [Prod.norm_def,hr.le] using hb
  have htr := h i.pc s (hl.trans h₁).le
  have hf : (slide (-ψ) ∘ φ) 0 = 0 := (D.slides.2.seq N.out).zero
  have hg : (slide (-ψ) ∘ φ) (0,0,z) = (0,0,z) := by
    simp [(ha (mem_closedBall_zero_iff.mpr hh)).1,slide,D.origin.1]
  rw [hf,hg] at htr
  obtain ⟨v,hv',he'⟩ := htr
  have hb' : v.labels = (B.convertWord w).map Prod.fst := by
    rw [hv',← he,s.schedule_map]
  have hc := change_clock (w := v.schedule) (v := B.convertWord w) (by rw [v.schedule_map]; exact hb')
  have hn : w ≠ [] := by
    rintro rfl
    have hzero : (0:State) = (0,0,z) := hw
    exact hz.ne' (congrArg (fun p : State => p.2.2) hzero)
  have hp : 0 < v.len := by
    rw [← v.labels_length,hb',List.length_map,B.convertWord_length]
    exact List.length_pos_iff.mpr hn
  refine ⟨v,hb',hc.1.trans (B.convertWord_changes hB w),hc.2,
    v.time_pos_iff.mpr hp,?_,by rwa [← hs']⟩
  have hK' : K*s.time ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl.le hK.le).trans h₃.le
  nlinarith only [(abs_le.mp he').2,hl,mul_le_mul_of_nonneg_right hK' s.nonneg]

end Switching.Two.Reduction
