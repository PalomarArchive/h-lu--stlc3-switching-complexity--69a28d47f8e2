module
public import MCSSStatementBase

public import GraphWeight

@[expose] public section

/-! Uniform agreement with the matrix surface, to a full order
beyond the weight-eight calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


theorem absorb {u v : ℝ → ℝ} (hu : u 0 = 0)
    (hd : ∀ s, HasDerivAt u (v s) s)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hkr : K*R ≤ 1/2)
    (h : ∀ s, |s| ≤ R → |v s| ≤ A+K*|u s|) (ht : |t| ≤ R) :
    |u t| ≤ 2*A*R := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self hr)) hc.abs.continuousOn
  have hm' := abs_le.mpr hm
  obtain ⟨z,hz,he⟩ := Paper.secant (v := v) hu hm' (fun z _ => hd z)
  have hz' := hz.trans hm'
  have hz₁ : |u z| ≤ |u m| := hmax (abs_le.mp hz')
  have hz₂ := (h z hz').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz₁ hk))
  have h₀ : |u m| ≤ (A+K*|u m|)*R := by
    rw [he,abs_mul] at hz₂ ⊢
    exact mul_le_mul hz₂ hm' (abs_nonneg _) ((abs_nonneg _).trans hz₂)
  apply le_trans (show |u t| ≤ |u m| from hmax (abs_le.mp ht))
  linarith only [h₀,mul_le_mul_of_nonneg_right hkr (abs_nonneg (u m))]

theorem uniform_control : ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ ∀ p, ‖p‖ ≤ δ → Control K p := by
  obtain ⟨K,hk,h⟩ := control
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨K,δ,hk,hδ,fun p hp => hb (mem_closedBall_zero_iff.mpr hp)⟩

theorem weighted :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ R, 0 ≤ R → R ≤ δ →
      ∀ s η, |s| ≤ R → |η| ≤ R^2 → |gap s η| ≤ M*R^10 := by
  obtain ⟨K,δ,hk,hδ,hh⟩ := uniform_control
  have hK := zero_lt_one.trans_le hk
  refine ⟨2*bound K,min (min 1 δ) (1/(2*K)),by unfold bound; positivity,by positivity,?_⟩
  intro R hr hd s η hs he
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hd
  obtain ⟨hr',hd'⟩ := le_min_iff.mp h₀
  have hkr : K*R ≤ 1/2 := by linarith only [(le_div_iff₀ (by positivity : 0 < 2*K)).mp h₁]
  have h := absorb (u := fun t => gap t η) (v := fun t => (rate (t,η)).2.2)
    (by simp [gap]) (fun t => gap_deriv t η) hr hK.le hkr
    (fun t ht => rate_bound hk hh hr hr' hd' ht he) hs
  exact h.trans_eq (by ring)

end Switching.Two.Affine.Graph
