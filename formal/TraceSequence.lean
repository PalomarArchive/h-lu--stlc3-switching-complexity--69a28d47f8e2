import TraceCompact

/-! Negative-axis words with no prior bound on the number of switches.
The extraction occurs before choosing any test function. -/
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

structure Curve (ν : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  range : MapsTo g Domain Domain
  left : g 0 = 0
  right : g 1 = 0
  lip : ∀ s ∈ Domain, ∀ t ∈ Domain, |g s-g t| ≤ ν*|s-t|

structure NegativeWords (F : Pair) (i : Kind) where
  z : ℕ → ℝ
  L : ℕ → ℝ
  trip : (n : ℕ) → Trip F i.allows 0 (0,0,z n)
  neg : ∀ n, z n < 0
  time : ∀ n, (trip n).time = 2*L n
  small : Tendsto L atTop (𝓝[>] 0)

namespace NegativeWords
variable (S : NegativeWords F i)

def sub {σ : ℕ → ℕ} (hσ : StrictMono σ) : NegativeWords F i where
  z := S.z ∘ σ
  L := S.L ∘ σ
  trip n := S.trip (σ n)
  neg n := S.neg (σ n)
  time n := S.time (σ n)
  small := S.small.comp hσ.tendsto_atTop

def Bounded (S : NegativeWords F i) (k : ℕ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop, ((S.trip n).len:ℝ)*(S.L n)^(gamma k i) ≤ H

theorem Bounded.sub {S : NegativeWords F i} {σ : ℕ → ℕ} (h : S.Bounded k)
    (hσ : StrictMono σ) : (S.sub hσ).Bounded k := by
  obtain ⟨H,hH,hh⟩ := h
  exact ⟨H,hH,hσ.tendsto_atTop.eventually hh⟩

theorem descents (J : Shape F k) : ∀ᶠ n in atTop, Descent J (S.L n) (S.trip n) := by
  filter_upwards [S.small.eventually J.descent] with n h
  exact h (S.trip n) i.pc (S.neg n) (S.time n)

def Approximates (J : Shape F k) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {s q}, (S.trip n).Trace s q →
    |J.scaleQ (S.L n) q-g (s/S.L n)| ≤ ε

theorem limit (J : Shape F k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ g : ℝ → ℝ, Curve J.ν g ∧
      (S.sub hσ).Approximates J g := by
  let f := fun n => J.envelope (S.L n) (S.trip n)
  obtain ⟨σ,hσ,g,hg,h⟩ := compact_curves J.νpos f
    (fun _ => J.env_lip _ _) (fun _ _ ht => J.env_range _ _ ht)
  have hc (t : ℝ) (ht : t ∈ Domain) : Tendsto (fun n => f (σ n) t) atTop (𝓝 (g t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h _ (half_pos he)] with n hn
    rw [Real.dist_eq]
    exact (hn _ ht).trans_lt (half_lt_self he)
  have hd := (S.sub hσ).descents J
  refine ⟨σ,hσ,g,⟨hg,?_,?_,?_,?_⟩,?_⟩
  · intro t ht
    exact isClosed_Icc.mem_of_tendsto (hc _ ht)
      (Eventually.of_forall fun n => J.env_range _ _ ht)
  · apply tendsto_nhds_unique (hc _ (left_mem_Icc.mpr zero_le_one))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (J.env_zero _ _).symm)
  · apply tendsto_nhds_unique (hc _ (right_mem_Icc.mpr zero_le_one))
    apply tendsto_const_nhds.congr'
    filter_upwards [hd] with n hn
    exact (J.env_one hn).symm
  · intro s hs t ht
    apply le_of_tendsto ((hc _ hs).sub (hc _ ht)).abs
    filter_upwards with n
    have hl := (J.env_lip (S.L (σ n)) (S.trip (σ n))).dist_le_mul s t
    rw [Real.dist_eq,Real.dist_eq] at hl
    exact hl
  · intro ε he
    have hε := half_pos he
    filter_upwards [hd,h _ hε,(S.sub hσ).small.eventually (J.env_close hε)]
      with n hn h₁ h₂ s q hs
    have h₃ := hs.mem hn.pc
    rw [hn.clock] at h₃
    have h₄ : s/(S.sub hσ).L n ∈ Domain :=
      ⟨div_nonneg h₃.1 hn.pos.le,(div_le_one hn.pos).mpr h₃.2⟩
    exact (abs_sub_le _ _ _).trans ((add_le_add (h₂ hn hs) (h₁ _ h₄)).trans
      (add_halves ε).le)
end NegativeWords

end Switching.Two
