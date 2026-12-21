module
public import MCSSStatementBase

public import PaperScaleWord
public import SwitchGeometry

@[expose] public section

/-! The blow-up of the original Euclidean target ball. Its horizontal
coordinates are uniformly O(σ⁴), O(σ³), respectively, and the scaled
height differs from the original height divided by B by O(B). -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}


theorem tangent_error (h : Affine.Flow.Tangent φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (0:State), ‖φ p-p‖ ≤ K*‖p‖^2 := by
  obtain ⟨Q,hQ⟩ := h.analytic
  obtain ⟨K,hK,hb⟩ := hQ.isBigO_image_sub_norm_mul_norm_sub.exists_pos
  have ht : Tendsto (fun p : State => (p,(0:State))) (𝓝 (0:State)) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually hb.bound] with p hp
  have hd : Q 1 (fun _ => p) = p := by
    have he := congrArg (fun L : State →L[ℝ] State => L p) (hQ.hasFDerivAt.unique h.deriv)
    rw [show (fun _ : Fin 1 => p) = Fin.snoc (0 : Fin 0 → State) p by
      funext i; fin_cases i; rfl]
    exact he
  change ‖φ p-φ 0-Q 1 (fun _ => p-0)‖ ≤ K*‖‖(p,(0:State))-(0,0)‖*‖p-(0:State)‖‖ at hp
  simpa [h.zero,hd,Prod.norm_def,sq] using hp

def target (s : ℝ) (q : State) : State :=
  (q.1/s,q.2.1/s^2,q.2.2/s^5)

theorem target_eq (hs : 0 < s) (q : State) : dilation (s,target s q) = q := by
  ext <;> simp [dilation,target] <;> field_simp

theorem target_estimate (h : Affine.Flow.Tangent φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ p : State, ‖p‖ ≤ s^5 →
        let b := target s (φ p)
        |b.1| ≤ 2*s^4 ∧ |b.2.1| ≤ 2*s^3 ∧ |b.2.2-p.2.2/s^5| ≤ K*s^5 := by
  obtain ⟨K,hK,hb⟩ := tangent_error h
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  refine ⟨K,hK,?_⟩
  filter_upwards [small_pos,small_power 1 hr (by decide : 0 < 5),
    small_power K zero_lt_one (by decide : 0 < 5)] with s hs ha hk p hp
  rw [one_mul] at ha
  have h₁ := hh (mem_closedBall_zero_iff.mpr (hp.trans ha))
  have h₂ : ‖φ p-p‖ ≤ K*(s^5)^2 :=
    h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) hK.le)
  have h₃ : ‖φ p‖ ≤ 2*s^5 := by
    have hv := norm_sub_le (φ p-p) (-p)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hv
    linarith only [hv,hp,h₂,mul_le_mul_of_nonneg_right hk (pow_pos hs 5).le]
  obtain ⟨hx,hy,_⟩ := box.mp h₃
  have hz : |(φ p).2.2-p.2.2| ≤ K*(s^5)^2 := (box.mp h₂).2.2
  simp only [target,← sub_div,abs_div,abs_of_pos hs,abs_of_pos (pow_pos hs _)]
  refine ⟨(div_le_iff₀ hs).mpr ?_,(div_le_iff₀ (pow_pos hs _)).mpr ?_,
    (div_le_iff₀ (pow_pos hs _)).mpr ?_⟩
  · linarith only [hx]
  · linarith only [hy]
  linarith only [hz]


theorem target_tube (h : Affine.Flow.Tangent φ) {δ ε : ℝ} (hd : 0 < δ)
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ euclidean ((1-ε)*s^5),
      let b := target s (φ p)
      |b.1| ≤ δ ∧ |b.2.1| ≤ δ ∧ b.2.2 ∈ Icc (-1+ε/4) 2 := by
  obtain ⟨K,_,hh⟩ := target_estimate h
  filter_upwards [hh,small_pos,small_power 2 hd (by decide : 0 < 4),
    small_power 2 hd (by decide : 0 < 3),small_power K (half_pos he) (by decide : 0 < 5)]
    with s hh hs h₁ h₂ h₃ p hp
  have h₀ := pow_pos hs 5
  have hp' := euclidean_box (mul_pos (sub_pos.mpr he') h₀) hp
  have hu := hp'.trans (mul_le_of_le_one_left h₀.le (show 1-ε ≤ 1 by linarith))
  obtain ⟨hx,hy,hz⟩ := hh p hu
  have hh' : |p.2.2/s^5| ≤ 1-ε := by
    rw [abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    exact (box.mp hp').2.2
  refine ⟨hx.trans h₁,hy.trans h₂,?_,?_⟩
  · linarith only [(abs_le.mp hz).1,(abs_le.mp hh').1,h₃,he]
  linarith only [(abs_le.mp hz).2,(abs_le.mp hh').2,h₃,he]

end Blowup

end Switching.Two.Paper
