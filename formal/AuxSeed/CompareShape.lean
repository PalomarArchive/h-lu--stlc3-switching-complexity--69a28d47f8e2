module

public import AuxSeed.CoarsePeak

@[expose] public section

/-! Freeze only the vertical argument of each normalized vector field.
The second component now solves a closed scalar comparison equation
driven by the same horizontal coordinate and the same control. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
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

def planeProj (q : State) : State := (q.1,q.2.1,0)
def shadow (F : Pair) : Pair := fun j q => F j (planeProj q)

theorem planeProj_bound (hq : ‖a‖ ≤ r) : ‖planeProj a‖ ≤ r := by
  have hr := (norm_nonneg _).trans hq
  rw [box] at hq ⊢
  exact ⟨hq.1,hq.2.1,by simpa [planeProj] using hr⟩

theorem planeProj_smooth : ContDiffAt ℝ 1 planeProj 0 := by unfold planeProj; fun_prop

theorem act_shadow (F : Pair) (u : ℝ) (q : State) :
    act (shadow F) u q = act F u (planeProj q) := rfl

namespace Shape
variable (J : Shape F k)

def comparison : Shape (shadow F) k where
  order := J.order
  smooth j := (show ContDiffAt ℝ 1 (F j) (planeProj 0) from J.smooth j).comp 0 planeProj_smooth
  r := J.r
  pos := J.pos
  M := J.M
  big := J.big
  B := J.B
  v := J.v
  localB := J.localB
  localv := J.localv
  slope := J.slope
  dx u hu q hq := J.dx u hu _ (planeProj_bound hq)
  horiz u hu q hq := by
    have hx := J.horiz u hu _ (planeProj_bound hq)
    simp only [planeProj,abs_zero,add_zero] at hx
    rw [act_shadow]
    exact hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) J.Mpos.le)
  low u hu q hq := by
    have hx := J.low u hu _ (planeProj_bound hq)
    simp only [planeProj,abs_zero,add_zero] at hx
    rw [act_shadow]
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg _)) J.Mpos.le) _) hx
  high u hu q hq := by
    have hx := J.high u hu _ (planeProj_bound hq)
    simp only [planeProj,abs_zero,add_zero] at hx
    rw [act_shadow]
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg _)) J.Mpos.le))

theorem flat : Flat J.comparison := by
  intro u hu q hq
  have hx := J.horiz u hu _ (planeProj_bound hq)
  simp only [planeProj,abs_zero,add_zero] at hx
  exact hx

end Shape

def Jet.comparison (A : Jet J) : Jet J.comparison where
  β := A.β
  d := A.d
  dv := A.dv
  βpos := A.βpos
  dpos := A.dpos
  dnz := A.dnz
  smoothB := A.smoothB
  smoothv := A.smoothv
  deriv := A.deriv
  vertical := A.vertical

end ProofSeedSwitching.Two
