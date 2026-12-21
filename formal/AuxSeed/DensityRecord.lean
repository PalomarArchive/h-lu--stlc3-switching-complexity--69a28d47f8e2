module

public import AuxSeed.DensityLimit
public import AuxSeed.CompareShape

@[expose] public section

/-! The scalar equation evaluated at vertical coordinate zero. An extra
coordinate integrates p(e² − D x^(2k)). It has no influence on x or e
and will be removed from the resulting words. The coefficient D may be
chosen freely to make a fixed positive budget supercritical. -/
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
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

def recorder (F : Pair) (k : ℕ) (D : ℝ) : Pair := fun j q =>
  ((F j (planeProj q)).1,(F j (planeProj q)).2.1,
    if j then q.2.1^2-D*q.1^(2*k) else 0)

theorem recorder_z (F : Pair) (k : ℕ) (D u : ℝ) (q : State) :
    (act (recorder F k D) u q).2.2 = wt u*(q.2.1^2-D*|q.1|^(2*k)) := by
  simp [act,recorder,(even_two_mul k).pow_abs]

namespace Shape
variable (J : Shape F k)

def recording (hD : 1 ≤ D) : Shape (recorder F k D) k where
  order := J.order
  smooth j := by
    have hf := J.comparison.smooth j
    cases j <;> exact hf.fst.prodMk (hf.snd.fst.prodMk (by dsimp [recorder]; fun_prop))
  r := J.r
  pos := J.pos
  M := J.M+D
  big := by linarith [J.big]
  B := J.B
  v := J.v
  localB := J.localB
  localv := J.localv
  slope := J.slope
  dx u hu q hq := J.comparison.dx u hu q hq
  horiz u hu q hq := (J.comparison.horiz u hu q hq).trans
    (mul_le_mul_of_nonneg_right (show J.M ≤ J.M+D by linarith) (by positivity))
  low u hu q _ := by
    rw [recorder_z]
    have hM := J.Mpos
    have hd : 0 < D := by linarith
    obtain ⟨hp,hq⟩ := wt_mem hu
    linarith only [mul_nonneg hp (sq_nonneg q.2.1),
      mul_le_mul_of_nonneg_right hq (show 0 ≤ D*|q.1|^(2*k) by positivity),
      show 0 ≤ J.M*|q.1|^(2*k) by positivity,show 0 ≤ (J.M+D)*|q.2.2| by positivity]
  high u hu q _ := by
    rw [recorder_z]
    have hM := J.Mpos
    have hd : 0 < D := by linarith
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (wt_mem hu).1
    linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ J.M+D by linarith) (sq_nonneg q.2.1),
      mul_le_mul_of_nonneg_right (show 1/8 ≤ D by linarith) (pow_nonneg (abs_nonneg q.1) (2*k))]
end Shape

namespace Jet
variable (A : Jet J)
def recording (hD : 1 ≤ D) : Jet (J.recording hD) where
  β := 1
  d := D
  dv := A.dv
  βpos := one_pos
  dpos := zero_lt_one.trans_le hD
  dnz := A.dnz
  smoothB := A.smoothB
  smoothv := A.smoothv
  deriv := A.deriv
  vertical := by
    refine ⟨0,le_rfl,?_⟩
    intro ε hε
    filter_upwards with q u hu
    have := (wt_mem hu).1
    rw [recorder_z]
    simp only [one_mul,sub_self,abs_zero,zero_mul,add_zero]
    positivity

theorem recording_K (i : Kind) (hD : 1 ≤ D) :
    A.β*(A.recording hD).K i = A.K i := by
  cases i <;> simp [K,recording,k₂,Shape.k₁,Shape.p₀,Shape.recording] <;> ring

theorem recording_price (i : Kind) (μ : ℝ) (hD : 1 ≤ D) :
    A.β*(A.recording hD).price i μ = A.price i μ := by
  rw [price,← mul_div_assoc,← mul_assoc,A.recording_K]
  rfl

theorem recording_gain (i : Kind) (μ : ℝ) :
    ∃ D : ℝ, ∃ hD : 1 ≤ D, 0 < (A.recording hD).gain i μ := by
  have hb := Bstar_pos J.νpos k
  have hβ := A.βpos
  let D := max 1 (A.price i μ/(A.β*Bstar J.ν k)+1)
  have hD : 1 ≤ D := le_max_left _ _
  have h₀ : A.price i μ/(A.β*Bstar J.ν k) < D :=
    (lt_add_of_pos_right _ one_pos).trans_le (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  change 0 < D*Bstar J.ν k-(A.recording hD).price i μ
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ hβ.le
  rw [A.recording_price]
  linarith only [(div_lt_iff₀ (by positivity)).mp h₀]
end Jet

end ProofSeedSwitching.Two
