module
public import MCSSStatementBase

public import ActiveTrace

@[expose] public section

/-! The variation of a primitive on any subinterval of a real leg
is bounded by a multiple of the elapsed active time plus a nonnegative
charge. The whole-leg charge bounds every partial one. -/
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

namespace Along
variable (hf : Along F f φ)
include hf

theorem segment {v : Leg F u a b} (hu : PC u)
    (h : v.On (fun q => |φ u q| ≤ ν*wt u+ε+K*(wt u*errSq q)))
    (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ v.h) :
    |f (v.g t)-f (v.g s)| ≤ ν*(wt u*t-wt u*s)+ε*v.h+K*(wt u*v.integral errSq) := by
  have hW := (wt_mem hu).1
  have hi : Icc s t ⊆ Icc 0 v.h := Icc_subset_Icc hs ht
  have ho : Ioo s t ⊆ Ioo 0 v.h := Ioo_subset_Ioo hs ht
  have h₀ := (cont_err.comp_continuousOn v.cont).mono hi
  have h₁ := integrate_abs hst ((hf.cont.comp_continuousOn v.cont).mono hi)
    (d := fun x => φ u (v.g x)) (fun x hx => hf.diff v x (ho hx))
    (g := fun t => ν*wt u+ε+K*(wt u*errSq (v.g t)))
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul h₀)))
    (fun _ hx => h _ (Ioo_subset_Icc_self (ho hx)))
  have hG : ContinuousOn (fun t => K*(wt u*errSq (v.g t))) (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.mul h₀)
  simp only [Function.comp_apply] at h₁
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hG.intervalIntegrable_of_Icc hst),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h₁
  have h₂ : (∫ x in s..t, errSq (v.g x)) ≤ v.integral errSq :=
    intervalIntegral.integral_mono_interval hs hst ht
      (Eventually.of_forall fun _ => sq_nonneg _) (v.integrable cont_err)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hW)
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (show t-s ≤ v.h by linarith) he]

theorem segment_abs {v : Leg F u a b} (hu : PC u)
    (h : v.On (fun q => |φ u q| ≤ ν*wt u+ε+K*(wt u*errSq q)))
    (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hs : s ∈ Icc 0 v.h) (ht : t ∈ Icc 0 v.h) :
    |f (v.g t)-f (v.g s)| ≤ ν*|wt u*t-wt u*s|+ε*v.h+K*(wt u*v.integral errSq) := by
  have hW := (wt_mem hu).1
  rcases le_total s t with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h' hW))]
    exact hf.segment hu h he hK hs.1 h' ht.2
  rw [abs_sub_comm,abs_sub_comm (wt u*t),abs_of_nonneg
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h' hW))]
  exact hf.segment hu h he hK ht.1 h' hs.2
end Along

end Switching.Two
