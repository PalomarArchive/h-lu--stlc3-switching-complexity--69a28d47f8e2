module

public import AuxSeed.RelativeCompare
public import AuxSeed.RelativeExamples

@[expose] public section

/-! The three relative bounds of Section 2 for all short returns to
x=0. The transverse coordinate in these hypotheses is already the
deviation from the graph. The scalar comparison uses exactly the same
control values and strictly positive durations on every leg. -/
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


def Key (F : Pair) (k : ℕ) (β d : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b : State}
    (w : Trip F C 0 b), (∀ {u}, C u → PC u) → w.time = 2*L → b.1 = 0 →
    (∃ b', ∃ w' : Trip (shadow F) C 0 b', Synchronized w w') ∧
    ∀ {b'} {w' : Trip (shadow F) C 0 b'}, Synchronized w w' → ∀ W : ℝ, Peaks w W →
      W ≤ D*(β*w'.energy + w'.amplitude k) ∧
      Trip.Paired (fun q q' => q.1 = q'.1 ∧ |q.2.1-q'.2.1| ≤ D*L*W) w w' ∧
      |b.2.2-(β*w'.energy-d*w'.amplitude k)| ≤ D*L*(β*w'.energy+w'.amplitude k)

theorem Relative.key (J : Shape F k) (h : Relative F k β d) (hβ : 0 < β) (hd : 0 < d) :
    Key F k β d := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨M,hM,hM'⟩ := h.actual J hβ hd
  let K := 4*U.L
  let i := 2*M*(1+1/β)
  let j := M*(1+1/β)+(M+β)*K*i
  let D := i+j+K
  have hK : 0 < K := mul_pos (by norm_num) U.Lpos
  have hi : 0 < i := by unfold i; positivity
  have hj : 0 < j := by unfold j; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [small_pos,small_lt one_pos,small_mul (M*K) (by norm_num : (0:ℝ) < 1/2),
    hM',U.energy_replace,J.scalar_exists] with L hL hl hs ha hr hc₀ C b w hc ht hx
  refine ⟨hc₀ w hc ht,?_⟩
  intro b' w' hp W hW
  obtain ⟨h₁,h₂⟩ := ha w hc ht hx W hW
  obtain ⟨h₃,h₄⟩ := hr hc ht hx hp W hW
  have ht' : w.amplitude k = w'.amplitude k := hp.horizontal (fun x => |x|^(2*k))
  rw [← ht']
  have h₅ := w'.en_nonneg hc
  have h₆ := w.amp_nonneg hc k
  have h₇ := add_nonneg (mul_nonneg hβ.le h₅) h₆
  obtain ⟨h₈,h₉⟩ := price_replace hβ hM hK hL hl.le hs.le hW.nonneg h₅ h₆ h₁ h₂ h₄
  have hd₁ : i ≤ D := by unfold D; linarith
  have hd₂ : j ≤ D := by unfold D; linarith
  have hd₃ : 4*U.L ≤ D := by change K ≤ D; unfold D; linarith
  exact ⟨h₈.trans (mul_le_mul_of_nonneg_right hd₁ h₇),
    h₃.imp (fun _ _ hq => ⟨hq.1,hq.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd₃ hL.le) hW.nonneg)⟩),
    h₉.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd₂ hL.le) h₇)⟩

theorem Affine.key : Key Affine.model 4 (3/2) (369589791/1120) := by
  obtain ⟨J,_⟩ := Affine.named
  exact Affine.relative.key J (by norm_num) (by norm_num)

theorem Quadratic.key : Key Quadratic.model 4 1 (7/16) := by
  obtain ⟨J,_⟩ := Quadratic.named
  exact Quadratic.relative.key J (by norm_num) (by norm_num)

theorem Family.key (k : ℕ) (hk : 4 ≤ k) : Key (Family.model k) k 1 1 := by
  obtain ⟨J,_⟩ := Family.named k hk
  exact (Family.relative k).key J one_pos one_pos

end ProofSeedSwitching.Two
