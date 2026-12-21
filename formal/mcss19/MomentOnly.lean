import PaperTraceResults

/-! Lemma 4.2 on any sequence for which just the low moment converges. The full continuous-test limit and the auxiliary convergence statements of Lemma 4.1 are not additional hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

open NegativeWords

theorem Selection.from_low (N₀ : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J₀ : Shape (centered M ψ) k) {S : NegativeWords (centered M ψ) i}
    {E₀ : ℕ → ℝ} (ha : Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^i.α) atTop (𝓝 a))
    (hq : ∀ᶠ n in atTop, S.countScale k n ≤ B) (hE : S.ScalarEnergy β E₀) :
    price c ν ν₁ β i*a^i.j ≤ liminf (S.cost E₀) atTop := by
  have hl : Tendsto (fun n => (S.trip n).normA i (S.L n)) atTop (𝓝 a) := by
    apply ha.congr'
    filter_upwards [S.read_tests J₀] with n ht
    exact (ht _ (Real.continuous_rpow_const i.αpos.le)).2
  have hn : 0 ≤ a := ge_of_tendsto hl ((S.descents J₀).mono fun _ hw => (hw.normA i).1)
  let f := fun ε a : ℝ => (1-ε)*price c ν ν₁ β i*(max 0 (a-ε))^i.j
  have h₀ : Tendsto (fun ε => f ε a) (𝓝[>] 0) (𝓝 (f 0 a)) :=
    (show Continuous (fun ε => f ε a) by unfold f; fun_prop).continuousWithinAt
  rw [← show f 0 a = price c ν ν₁ β i*a^i.j by simp [f,max_eq_right hn]]
  apply le_of_tendsto h₀
  filter_upwards [small_pos,small_lt one_pos] with ε hε hε'
  have h₁ : Tendsto (fun n => f ε ((S.trip n).normA i (S.L n))) atTop (𝓝 (f ε a)) :=
    ((show Continuous (f ε) by unfold f; fun_prop).tendsto _).comp hl
  apply scaled_liminf (M := B^i.power*β*(J₀.cap+1)) h₁
  intro η hη
  filter_upwards [hq,hE,S.descents J₀,S.small.eventually (synchronized_bound N₀ D₀ J₀ i B hε hε')]
    with n hq' hE' hw hs
  obtain ⟨p,v,hp,hv⟩ := hE'
  obtain ⟨h₂,h₃⟩ := hs hw hq' hp
  rw [cost,hv,hp.counts.2.2]
  exact ⟨h₂.trans (le_add_of_nonneg_right hη.le),h₃.trans (le_add_of_nonneg_right hη.le)⟩

/-- A bound on the prescribed physical budget. No convergence of that
budget is required, and all conditions may hold only eventually. -/
def FiniteScale (S : NegativeWords G i) (k : ℕ) (N : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (S.trip n).len ≤ N n+1 ∧ S.L n ≤ T n ∧
    (N n:ℝ)*(T n)^(gamma k i) ≤ C

theorem FiniteScale.bounded {S : NegativeWords G i} {N : ℕ → ℕ} {T : ℕ → ℝ}
    (h : FiniteScale S k N T) (hk : 4 ≤ k) : S.Bounded k := by
  obtain ⟨_,hc,hh⟩ := h
  exact S.bounded_of_budget hk N T hc hh

theorem count_bounded {S : NegativeWords G i} (hb : S.Bounded k) :
    ∃ B : ℝ, ∀ᶠ n in atTop, S.countScale k n ≤ B := by
  obtain ⟨B,_,h⟩ := hb
  refine ⟨B,?_⟩
  filter_upwards [h,S.small.eventually small_pos] with n hn hp
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (S.trip n).live_le)
      (Real.rpow_nonneg hp.le _)).trans hn

end Switching.Two.Paper
