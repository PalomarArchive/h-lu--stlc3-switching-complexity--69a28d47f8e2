module
public import MCSSStatementBase

public import CompareWord

@[expose] public section

/-! Stability of the scalar comparison, with the absolute error
budget propagated from the elapsed time, including zero-weight legs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

namespace Room
variable (U : Room J)

theorem shadow_lip (hu : PC u) (ha : ‖a‖ ≤ U.d) (hb : ‖b‖ ≤ U.d)
    (hx : a.1 = b.1) (he : |a.2.1-b.2.1| ≤ H) (hz : |a.2.2| ≤ H) :
    |(act F u a).2.1-(act (shadow F) u b).2.1| ≤ U.L*H := by
  have h₀ : 0 ≤ H := (abs_nonneg _).trans hz
  have h : ‖a-planeProj b‖ ≤ H := by
    rw [box]
    simp only [planeProj,Prod.fst_sub,Prod.snd_sub,hx,sub_self,abs_zero,sub_zero]
    exact ⟨h₀,he,hz⟩
  exact ((box.mp (U.lip u hu _ _ ha (planeProj_bound hb))).2.1).trans
    (mul_le_mul_of_nonneg_left h U.Lpos.le)

theorem compare_leg {p : Leg F u a b} {p' : Leg (shadow F) u a' b'}
    (hu : PC u) (ht : p.h = p'.h) (hx : ∀ t ∈ Icc 0 p.h, (p.g t).1 = (p'.g t).1)
    (hs : p.On (fun q => ‖q‖ ≤ U.d)) (hs' : p'.On (fun q => ‖q‖ ≤ U.d))
    (hw : p.On (fun q => |q.2.2| ≤ H)) (he : |a.2.1-a'.2.1| ≤ U.L*H*l)
    (hl : 0 ≤ l) (hT : U.L*(l+p.h) < 1) :
    ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-(p'.g t).2.1| ≤ U.L*H*(l+p.h) := by
  let f := fun t => (p.g t).2.1-(p'.g t).2.1
  have hH : 0 ≤ H := (abs_nonneg _).trans hw.left
  have hL := U.Lpos
  have hf : ContinuousOn f (Icc 0 p.h) :=
    p.cont.snd.fst.sub (by rw [ht]; exact p'.cont.snd.fst)
  have hstep {M : ℝ} (hm : H ≤ M) (h : ∀ t ∈ Icc 0 p.h, |f t| ≤ M)
      (t : ℝ) (hₜ : t ∈ Icc 0 p.h) : |f t| ≤ U.L*M*(l+p.h) := by
    have h₀ (s : ℝ) (h : s ∈ Ioo 0 t) : s ∈ Ioo 0 p.h := Ioo_subset_Ioo_right hₜ.2 h
    have h₁ := mvtAbs hₜ.1 (hf.mono (Icc_subset_Icc_right hₜ.2))
      (d := fun s => (act F u (p.g s)).2.1-(act (shadow F) u (p'.g s)).2.1)
      (fun s hh => (p.dy _ (h₀ _ hh)).sub (p'.dy _ (ht ▸ h₀ _ hh)))
      (L := U.L*M) (by
        intro s hh
        have hₛ := Ioo_subset_Icc_self (h₀ s hh)
        exact U.shadow_lip hu (hs _ hₛ) (hs' _ (ht ▸ hₛ)) (hx _ hₛ)
          (h _ hₛ) ((hw _ hₛ).trans hm))
    have h₂ : f 0 = a.2.1-a'.2.1 := by simp [f,p.start,p'.start]
    have h₃ := abs_sub_le (f t) (f 0) 0
    rw [sub_zero,sub_zero] at h₃
    rw [h₂] at h₃ h₁
    have hM := hH.trans hm
    linarith only [h₁,h₃,he,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hL.le) hl,mul_le_mul_of_nonneg_left hₜ.2
        (mul_nonneg hL.le hM)]
  obtain ⟨s,hs₀,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.pos.le) hf.abs
  have hmax' (t : ℝ) (hₜ : t ∈ Icc 0 p.h) : |f t| ≤ |f s| := hmax hₜ
  rcases le_total |f s| H with h|h
  · exact hstep le_rfl fun t ht => (hmax' t ht).trans h
  have h₁ := hstep h hmax' s hs₀
  have h₂ : |f s| ≤ H := by
    by_contra! h'
    linarith only [h₁,mul_lt_mul_of_pos_right hT (hH.trans_lt h')]
  exact hstep le_rfl fun t ht => (hmax' t ht).trans h₂
end Room

end Switching.Two
