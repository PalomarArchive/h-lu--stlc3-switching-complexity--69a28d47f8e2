module
public import MCSSStatementBase

public import TraceLimit
public import SharpMoments
public import SharpScale

@[expose] public section

/-! Moment inequalities and noncollapse for every limiting curve
obtained by extraction. -/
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

namespace NegativeWords
variable {S : NegativeWords F i}

theorem bounded_of_budget (S : NegativeWords F i) (hk : 4 ≤ k) (N : ℕ → ℕ) (T : ℕ → ℝ)
    (hM : 0 < M)
    (hb : ∀ᶠ n in atTop, (S.trip n).len ≤ N n+1 ∧ S.L n ≤ T n ∧
      (N n:ℝ)*(T n)^(gamma k i) ≤ M) : S.Bounded k := by
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [hb,S.small.eventually small_pos,S.small.eventually (small_lt one_pos)]
    with n hn hp ht
  have hγ := gamma_pos hk i
  have h₁ := Real.rpow_le_rpow hp.le hn.2.1 hγ.le
  have h₂ := Real.rpow_le_one hp.le ht.le hγ.le
  have h₃ : ((S.trip n).len:ℝ) ≤ (N n:ℝ)+1 := by exact_mod_cast hn.1
  apply (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hp.le _)).trans
  linarith only [h₂,hn.2.2,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (N n))]

def highMomentLimit (g : ℝ → ℝ) (k : ℕ) := ∫ t in (0:ℝ)..1, (g t)^(2*k)

theorem Converges.bounds (h : S.Converges g) (J : Shape F k) :
    highMomentLimit g k ≤ Bstar J.ν k ∧
    highMomentLimit g k ≤ Bstar J.ν k*(NegativeWords.moment g i.α/Astar J.ν i)^i.j := by
  have ha := Astar_pos J.νpos i
  have h₁ := h.high k
  have h₂ := (h.low.pow i.j).const_mul (Bstar J.ν k)
  constructor
  · apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto h₁
    filter_upwards [S.descents J,S.small.eventually (J.moments i he)] with n hn h'
    exact (h' hn).1
  · rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ha _)]
    apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto_of_tendsto (h₁.mul_const _) (h₂.add_const ε)
    filter_upwards [S.descents J,S.small.eventually (J.moments i he)] with n hn h'
    exact (h' hn).2

theorem Converges.positive (h : S.Converges g) (J : Shape F k) (hb : S.Bounded k) :
    0 < highMomentLimit g k := by
  obtain ⟨H,hH,hb⟩ := hb
  obtain ⟨δ,hδ,h₁⟩ := J.noncollapse i hH
  refine hδ.trans_le (ge_of_tendsto (h.high k) ?_)
  filter_upwards [S.descents J,hb] with n hn h'
  have hp := hn.pos
  exact (le_div_iff₀ (pow_pos hp _)).mpr (h₁ hn h')

theorem moments (S : NegativeWords F i) (J : Shape F k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ g : ℝ → ℝ, Curve J.ν g ∧
      (S.sub hσ).Converges g ∧
      (∀ r : ℝ, 0 < r → Tendsto
        (fun n => (S.trip (σ n)).test (S.L (σ n)) (fun x => x^r)) atTop (𝓝 (moment g r))) ∧
      highMomentLimit g k ≤ Bstar J.ν k ∧
      highMomentLimit g k ≤ Bstar J.ν k*(moment g i.α/Astar J.ν i)^i.j ∧
      (S.Bounded k → 0 < highMomentLimit g k) := by
  obtain ⟨σ,hσ,g,hg,ha⟩ := S.limit J
  have h := ha.converges hg
  exact ⟨σ,hσ,g,hg,h,fun _ hr => h.moment hr,(h.bounds J).1,(h.bounds J).2,
    fun hb => h.positive J (hb.sub hσ)⟩
end NegativeWords

end Switching.Two
