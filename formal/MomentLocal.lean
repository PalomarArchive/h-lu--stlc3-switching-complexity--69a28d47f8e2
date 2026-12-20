import MomentBounds
import CompareCost

/-! The liminf of the local energy with q equal to the active count.
The conclusion holds for the scalar comparison on every synchronized
word as well as for the transverse component of the actual trajectory. -/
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

theorem scaled_liminf {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 x))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a n ≤ b n+ε ∧ b n ≤ M+ε) :
    x ≤ liminf b atTop := by
  have hb := (isBoundedUnder_of_eventually_le
    ((h 1 one_pos).mono (fun _ hn => hn.2))).isCoboundedUnder_ge
  apply le_of_forall_pos_le_add
  intro ε he
  have h₀ := half_pos he
  have h₁ := ha.eventually_const_le (show x-ε/2 < x by linarith)
  apply sub_le_iff_le_add.mp
  apply le_liminf_of_le hb
  filter_upwards [h₁,h _ h₀] with n hn h'
  linarith only [hn,h'.1]

namespace NegativeWords
variable {S : NegativeWords F i}

def ScalarEnergy (S : NegativeWords F i) (β : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ b', ∃ w' : Trip (shadow F) i.allows 0 b',
    Synchronized (S.trip n) w' ∧ E n = β*w'.energy

def cost (S : NegativeWords F i) (E : ℕ → ℝ) (n : ℕ) :=
  ((S.trip n).liveCount:ℝ)^i.power*E n/(S.L n)^(i.j+2)

theorem scalar_exists (S : NegativeWords F i) (J : Shape F k) (β : ℝ) :
    ∃ E, S.ScalarEnergy β E := by
  let P := fun (n : ℕ) (e : ℝ) => ∃ b', ∃ w' : Trip (shadow F) i.allows 0 b',
    Synchronized (S.trip n) w' ∧ e = β*w'.energy
  have h₁ (n : ℕ) : ∃ e : ℝ, (∃ e, P n e) → P n e := by
    by_cases h : ∃ e, P n e
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun hn => False.elim (h hn)⟩
  choose E hE using h₁
  refine ⟨E,?_⟩
  filter_upwards [S.small.eventually J.scalar_exists] with n hn
  obtain ⟨b',w',hp⟩ := hn _ i.pc (S.time n)
  exact hE n ⟨_,b',w',hp,rfl⟩

theorem Converges.actual_cost (h : S.Converges g) (A : Jet J) (hb : S.Bounded k) :
    A.K i*(NegativeWords.moment g i.α)^i.j ≤
      liminf (fun n => (S.trip n).scaledCost i A.β (S.L n)) atTop := by
  obtain ⟨M,_,hm⟩ := hb
  apply scaled_liminf (M := M^i.power*(A.β*J.cap)) ((h.low.pow i.j).const_mul _)
  intro ε he
  filter_upwards [hm,S.small.eventually (A.local_count i M he)] with n hn h₁
  obtain ⟨h₂,h₃⟩ := h₁ _ (S.neg n) (S.time n) hn
  exact ⟨h₂,h₃.trans (le_add_of_nonneg_right he.le)⟩

theorem Converges.scalar_cost (h : S.Converges g) (A : Jet J) (hb : S.Bounded k)
    {E : ℕ → ℝ} (hE : S.ScalarEnergy A.β E) :
    A.K i*(NegativeWords.moment g i.α)^i.j ≤ liminf (S.cost E) atTop := by
  obtain ⟨M,hM,hm⟩ := hb
  apply scaled_liminf (M := M^i.power*(A.β*J.cap)) ((h.low.pow i.j).const_mul _)
  intro ε he
  filter_upwards [hm,S.small.eventually (A.scalar_cost i hM he),hE] with n hn h₁ h₂
  obtain ⟨b',w',hp,h₃⟩ := h₂
  rw [cost,h₃,hp.counts.2.2]
  exact h₁ _ (S.neg n) (S.time n) hn hp

theorem local_cost (S : NegativeWords F i) (A : Jet J) (hb : S.Bounded k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ g : ℝ → ℝ, Curve J.ν g ∧
      (S.sub hσ).Converges g ∧ 0 < highMomentLimit g k ∧
      (∃ E, (S.sub hσ).ScalarEnergy A.β E) ∧ ∀ E, (S.sub hσ).ScalarEnergy A.β E →
        A.K i*(moment g i.α)^i.j ≤ liminf ((S.sub hσ).cost E) atTop := by
  obtain ⟨σ,hσ,g,hg,h,_,_,_,hp⟩ := S.moments J
  exact ⟨σ,hσ,g,hg,h,hp hb,(S.sub hσ).scalar_exists J _,fun _ hE =>
    h.scalar_cost A (hb.sub hσ) hE⟩
end NegativeWords

end Switching.Two
