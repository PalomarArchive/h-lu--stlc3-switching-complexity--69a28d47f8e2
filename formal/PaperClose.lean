module
public import MCSSStatementBase

public import PaperDrift
public import SharpClose

@[expose] public section

/-! Three strictly positive pieces in physical time with the exact
label sequence +, −, +. Their starting point is specified in the
uncentered analytic coordinates of the manuscript. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


def ClosingLaw (F : Pair) (ξ : State → State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ Q R : ℝ, 0 < Q ∧ 0 < R ∧ ∀ᶠ σ in 𝓝[>] 0,
      ∀ η : ℝ, |η| ≤ Q*σ^2 → ∀ b ∈ euclidean ((1-ε)*σ^5),
        ∃ w : Trip F End (ξ (0,η,-σ^5)) b, w.labels = [1,-1,1] ∧ w.time ≤ R*σ

theorem Normal.close (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) (hf : ∀ j, AnalyticAt ℝ (F j) 0) : ClosingLaw F ξ := by
  intro ε he he'
  obtain ⟨J,_,_⟩ := N.shape D B
  obtain ⟨U⟩ := room_exists J
  obtain ⟨C,ht,_,hc⟩ := N.chart D hf
  obtain ⟨Q,R,hQ,hR,hh⟩ := Closing.original_labels U .ends ht he he'
  obtain ⟨r,o,hr,_,ho⟩ := C.reverse
  obtain ⟨s,hs,hh'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
  obtain ⟨δ,hδ,hc'⟩ := short_stays (fun j => (C.changed j).continuousAt) hr
  have hd := lt_min hs hδ
  refine ⟨Q,2*R,hQ,by positivity,?_⟩
  filter_upwards [small_pos,hh,small_power Q hd (by decide : 0 < 2),
    small_power 1 hd (by decide : 0 < 5),small_mul R hδ] with σ hσ hh h₂ h₅ h₁ η hη b hb
  let a : State := (0,η,-σ^5)
  have ha : ‖a‖ ≤ min s δ :=
    box.mpr ⟨by simp [a,hd.le],hη.trans h₂,by simpa [a,abs_of_pos hσ] using h₅⟩
  have hξ : C.back a = ξ a := by
    have hi : C.back a = (ξ ∘ slide ψ) a :=
      hh' (mem_closedBall_zero_iff.mpr (ha.trans (min_le_left _ _)))
    simpa [slide,a,D.origin.1] using hi
  obtain ⟨w,hl,hw⟩ := hh a b rfl hη rfl hb
  have hu := hc' Kind.ends.pc w (ha.trans (min_le_right _ _)) (hw.trans h₁.le)
  have hm : |w.total (fun _ => o) - w.time| ≤ w.time*1 := by
    apply w.time_error ho.rate
    apply hu.imp
    intro p hp
    exact abs_le.mpr ⟨by linarith [(ho.positive p hp).1],by linarith [(ho.positive p hp).2]⟩
  obtain ⟨v,hv,ht'⟩ := ho.duration_trip w Kind.ends.pc hu
  have hh : ∃ w : Trip F End (C.back a) (C.back (C.out b)),
      w.labels = [1,-1,1] ∧ w.time ≤ 2*R*σ :=
    ⟨v,hv.trans hl,ht'.le.trans (by linarith only [hw,(abs_le.mp hm).2])⟩
  rw [hξ,C.inverse] at hh
  exact hh

end Switching.Two.Paper
