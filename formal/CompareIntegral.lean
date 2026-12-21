module
public import MCSSStatementBase

public import CompareTube

@[expose] public section

/-! Active integrals are stable on synchronized words. The horizontal
moments agree exactly and the energies use different arguments. -/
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

namespace Trip.Paired
variable {P : State → State → Prop} {f g : State → ℝ} {w : Trip F C a b} {w' : Trip G C a' b'}

theorem integral_le (h : Paired P w w') (hc : ∀ {u}, C u → PC u)
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ q q', P q q' → f q ≤ g q') :
    w.active f ≤ w'.active g := by
  induction h with
  | nil => exact le_rfl
  | @cons a b c a' b' c' u hu s s' w w' ht hs _ ih =>
    rw [active_cons,active_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (wt_mem (hc hu)).1) ih
    unfold Leg.integral
    rw [← ht]
    exact intervalIntegral.integral_mono_on s.pos.le (s.integrable hf)
      (ht.symm ▸ s'.integrable hg) (fun t ht => hp _ _ (hs t ht))

theorem symm (h : Paired P w w') : Paired (fun q q' => P q' q) w' w := by
  induction h with
  | nil h => exact .nil h
  | cons ht hs _ ih => exact .cons ht.symm (ht ▸ hs) ih

theorem horizontal (h : Paired (fun q q' => q.1 = q'.1) w w') (f : ℝ → ℝ) :
    w.active (fun q => f q.1) = w'.active (fun q => f q.1) := by
  induction h with
  | nil => rfl
  | @cons a b c a' b' c' u hu s s' w w' ht hs _ ih =>
    rw [active_cons,active_cons,ih]
    congr 2
    unfold Leg.integral
    rw [← ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le s.pos.le]
    exact fun t ht => congrArg f (hs t ht)

theorem enrich (h : Paired P w w') {A B : State → Prop} (h₁ : w.On A) (h₂ : w'.On B) :
    Paired (fun q q' => P q q' ∧ A q ∧ B q') w w' := by
  induction h with
  | nil h => exact .nil ⟨h,h₁,h₂⟩
  | cons ht hs _ ih =>
    rw [On] at h₁ h₂
    exact .cons ht (fun t hₜ => ⟨hs _ hₜ,h₁.1 _ hₜ,h₂.1 _ (ht ▸ hₜ)⟩) (ih h₁.2 h₂.2)

theorem energy_gap (h : Paired P w w') (hc : ∀ {u}, C u → PC u)
    (hp : ∀ q q', P q q' → |errSq q-errSq q'| ≤ H)
    (hL : w.active (fun _ => H) = L*H) : |w.energy-w'.energy| ≤ L*H := by
  have h₁ := h.integral_le (g := fun q => errSq q+H) hc cont_err (cont_err.add (continuous_const (y := H)))
    (fun q q' he => by linarith only [(abs_le.mp (hp _ _ he)).2])
  have h₂ := h.symm.integral_le (g := fun q => errSq q+H) hc cont_err (cont_err.add (continuous_const (y := H)))
    (fun q q' he => by linarith only [(abs_le.mp (hp _ _ he)).1])
  have h₃ : w.active (fun _ => H) = w'.active (fun _ => H) := by
    have h₄ := h.integral_le hc (continuous_const (y := H)) (continuous_const (y := H))
      (fun _ _ _ => le_rfl)
    exact le_antisymm h₄ (h.symm.integral_le hc continuous_const continuous_const
      (fun _ _ _ => le_rfl))
  rw [w'.active_add cont_err continuous_const,← h₃,hL] at h₁
  rw [w.active_add cont_err continuous_const,hL] at h₂
  unfold energy
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Trip.Paired

end Switching.Two
