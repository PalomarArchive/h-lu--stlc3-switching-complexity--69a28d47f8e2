module
public import MCSSStatementBase

public import SharpWindow

@[expose] public section

/-! Uniform in all nonnegative integer budgets, including the transition
at the threshold. Infinite scaled budgets and the union of finite words
have the same asymptotic inradius. -/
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


namespace SharpBounds
variable (h : SharpBounds F k i R₀ C₀)
include h

theorem large (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ T in 𝓝[>] 0,
      |fullRadius F i.allows T/T^(2*k+1)-R₀| < ε ∧
      ∀ N : ℕ, L ≤ (N:ℝ)*T^(gamma k i) → |radius F i.allows T N/T^(2*k+1)-R₀| < ε := by
  have hε := half_pos he
  have hm : max 0 (R₀-ε) < R₀ := max_lt h.depth_pos (by linarith)
  obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop C₀).and
    ((profile_top R₀ C₀ (kind_pos i)).eventually (lt_mem_nhds hm))).exists
  obtain ⟨r,hr,hr'⟩ := exists_between hx'
  have hr₀ := (le_max_left _ _).trans_lt hr
  have hr₁ := (le_max_right _ _).trans_lt hr
  have hy : x < x+1 := by linarith
  refine ⟨x+1,(h.threshold_pos.trans hx).trans hy,?_⟩
  filter_upwards [small_pos,h.radius_lower hx hy hr₀ hr',h.upper.2.2.2.2 _ hε] with T hT hl hu
  have hv (N : ℕ) (hn : x+1 ≤ (N:ℝ)*T^(gamma k i)) :
      |radius F i.allows T N/T^(2*k+1)-R₀| < ε := by
    rw [abs_lt]; constructor <;> linarith only [hr₁,hl _ hn,(hu.2.2 N).2,he]
  refine ⟨?_,hv⟩
  have hp := Real.rpow_pos_of_pos hT (gamma k i)
  obtain ⟨N,hN⟩ := exists_nat_gt ((x+1)/T^(gamma k i))
  have hn := (div_lt_iff₀ hp).mp hN
  have hr₂ : r ≤ fullRadius F i.allows T/T^(2*k+1) :=
    (hl N hn.le).trans (div_le_div_of_nonneg_right
      (inradius_mono hu.1 (subset_iUnion (fun n => reach F i.allows T n) N)).2
      (pow_pos hT _).le)
  rw [abs_lt]; constructor <;> linarith only [hr₁,hr₂,hu.2.1,he]

theorem uniform (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
      |radius F i.allows T N/T^(2*k+1)-radiusProfile R₀ C₀ i.power ((N:ℝ)*T^(gamma k i))| < ε := by
  have hh := half_pos he
  obtain ⟨L,_,hl⟩ := h.large hh
  obtain ⟨M,hm⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (profile_top R₀ C₀ (kind_pos i)) _ hh)
  filter_upwards [h.compact_estimate (max L M) he,hl] with T h₀ h₁ N
  rcases le_total ((N:ℝ)*T^(gamma k i)) (max L M) with hN|hN
  · exact h₀ N hN
  rw [← Real.dist_eq]
  apply (dist_triangle _ R₀ _).trans_lt
  have h₂ := h₁.2 N ((le_max_left _ _).trans hN)
  rw [← Real.dist_eq] at h₂
  rw [dist_comm R₀]
  exact (add_lt_add h₂ (hm _ ((le_max_right _ _).trans hN))).trans_eq (add_halves ε)

theorem finite_law (n : ℝ → ℕ)
    (hn : Tendsto (fun T : ℝ => (n T:ℝ)*T^(gamma k i)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun T => radius F i.allows T (n T)/T^(2*k+1)) (𝓝[>] 0)
      (𝓝 (radiusProfile R₀ C₀ i.power x)) := by
  have hf := (profile_cont (r := R₀) (p := i.power) h.threshold_pos).continuousAt.tendsto.comp hn
  rw [Metric.tendsto_nhds] at hf ⊢
  intro ε he
  have hh := half_pos he
  filter_upwards [h.uniform hh,hf _ hh] with T h₁ h₂
  have h₃ := h₁ (n T)
  rw [← Real.dist_eq] at h₃
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₃ h₂).trans_eq (add_halves ε))

theorem infinite_law (n : ℝ → ℕ)
    (hn : Tendsto (fun T : ℝ => (n T:ℝ)*T^(gamma k i)) (𝓝[>] 0) atTop) :
    Tendsto (fun T => radius F i.allows T (n T)/T^(2*k+1)) (𝓝[>] 0) (𝓝 R₀) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨L,_,hl⟩ := h.large he
  filter_upwards [hl,hn.eventually (eventually_ge_atTop L)] with T h₁ h₂
  rw [Real.dist_eq]; exact h₁.2 _ h₂

theorem unrestricted_law :
    Tendsto (fun T => fullRadius F i.allows T/T^(2*k+1)) (𝓝[>] 0) (𝓝 R₀) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨_,_,hl⟩ := h.large he
  filter_upwards [hl] with T h₁
  rw [Real.dist_eq]; exact h₁.1
end SharpBounds

end Switching.Two
