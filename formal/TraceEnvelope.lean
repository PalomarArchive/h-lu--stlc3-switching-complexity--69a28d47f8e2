module
public import MCSSStatementBase

public import TraceRate

@[expose] public section

/-! The lower Lipschitz envelope on the trace. Although a jump may
visit more than one physical state at one active time, the estimates
are uniform over all of them. -/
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

namespace Shape
variable (J : Shape F k)

def cones (L : ℝ) (w : Trip F C a b) (t : ℝ) : Set ℝ :=
  {r | ∃ s q, w.Trace s q ∧ r = J.scaleQ L q+J.ν*|t-s/L|}

def envelope (L : ℝ) (w : Trip F C a b) (t : ℝ) := sInf (J.cones L w t)

theorem cones_ne (L : ℝ) (w : Trip F C a b) (t : ℝ) : (J.cones L w t).Nonempty :=
  ⟨_,0,a,w.initial,rfl⟩

theorem cones_lb (L : ℝ) (w : Trip F C a b) (t : ℝ) : 0 ∈ lowerBounds (J.cones L w t) := by
  rintro r ⟨s,q,_,rfl⟩
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg J.νpos.le (abs_nonneg _))

theorem env_nonneg (L : ℝ) (w : Trip F C a b) (t : ℝ) : 0 ≤ J.envelope L w t :=
  le_csInf (J.cones_ne L w t) fun _ h => J.cones_lb L w t h

theorem env_upper (L t : ℝ) {w : Trip F C a b} (h : w.Trace s q) :
    J.envelope L w t ≤ J.scaleQ L q+J.ν*|t-s/L| :=
  csInf_le ⟨0,J.cones_lb L w t⟩ ⟨s,q,h,rfl⟩

theorem env_le (L : ℝ) {w : Trip F C a b} (h : w.Trace s q) :
    J.envelope L w (s/L) ≤ J.scaleQ L q := by simpa using J.env_upper L (s/L) h

theorem env_zero (L : ℝ) (w : Trip F C 0 b) : J.envelope L w 0 = 0 := by
  apply le_antisymm _ (J.env_nonneg L w 0)
  simpa [scaleQ,scaleY] using J.env_le L w.initial

theorem env_one {w : Trip F C 0 (0,0,z)} (hw : Descent J L w) :
    J.envelope L w 1 = 0 := by
  apply le_antisymm _ (J.env_nonneg L w 1)
  simpa [scaleQ,scaleY,hw.clock,hw.pos.ne'] using J.env_le L w.terminal

theorem env_step (L : ℝ) (w : Trip F C a b) (x y : ℝ) :
    J.envelope L w x - J.ν*|x-y| ≤ J.envelope L w y := by
  apply le_csInf (J.cones_ne L w y)
  rintro r ⟨s,q,h,rfl⟩
  linarith only [J.env_upper L x h,mul_le_mul_of_nonneg_left (abs_sub_le x y (s/L)) J.νpos.le]

theorem env_lip (L : ℝ) (w : Trip F C a b) :
    LipschitzWith ⟨J.ν,J.νpos.le⟩ (J.envelope L w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := J.env_step L w y x
  rw [abs_sub_comm] at h
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  change - (J.ν*|x-y|) ≤ _ ∧ _ ≤ J.ν*|x-y|
  constructor <;> linarith only [h,J.env_step L w x y]

theorem env_range (L : ℝ) (w : Trip F C 0 b) (ht : t ∈ Icc (0:ℝ) 1) :
    J.envelope L w t ∈ Icc (0:ℝ) 1 := by
  refine ⟨J.env_nonneg _ _ _,?_⟩
  have h := J.env_step L w t 0
  rw [J.env_zero,sub_zero,abs_of_nonneg ht.1] at h
  exact (sub_nonpos.mp h).trans ((mul_le_of_le_one_right J.νpos.le ht.2).trans J.νlt.le)

theorem env_close (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → ∀ {s q}, w.Trace s q →
      |J.scaleQ L q-J.envelope L w (s/L)| ≤ ε := by
  filter_upwards [J.trace_Q he] with L h C z w hw s q hs
  rw [abs_of_nonneg (sub_nonneg.mpr (J.env_le L hs)),sub_le_comm]
  apply le_csInf (J.cones_ne L w (s/L))
  rintro _ ⟨t,q',ht,rfl⟩
  linarith only [(abs_le.mp (h hw hs ht)).2]
end Shape

end Switching.Two
