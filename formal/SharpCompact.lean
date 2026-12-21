module
public import MCSSStatementBase

public import SharpScale

@[expose] public section

/-! Passing continuous inequalities on bounded finite-dimensional sets to
nearby approximate constraints. This is used with finitely many moments,
without an extremal trajectory assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


section Compact
variable {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X} {f g : X → ℝ}

theorem compact_slack (hs : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hz : ∀ x ∈ S, g x ≤ 0 → f x ≤ 0) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, g x ≤ δ → f x ≤ ε := by
  let T := S ∩ f ⁻¹' Ici ε
  have ht : IsCompact T := hs.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici) inter_subset_left
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx,hm⟩ := ht.exists_isMinOn hT (hg.mono inter_subset_left)
    have hp : 0 < g x := lt_of_not_ge (fun h => he.not_ge
      ((show ε ≤ f x from hx.2).trans (hz _ hx.1 h)))
    refine ⟨g x/2,by positivity,?_⟩
    intro y hy h
    by_contra! htt
    have : g x ≤ g y := hm (show y ∈ T from ⟨hy,htt.le⟩)
    linarith
  · exact ⟨1,one_pos,fun y hy _ => le_of_not_gt fun h => hT ⟨y,hy,h.le⟩⟩

omit [T2Space X] in
theorem compact_bound (hs : IsCompact S) (hf : ContinuousOn f S) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ S, |f x| ≤ M := by
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn hf
  exact ⟨max 1 M, le_max_left _ _,fun x hx =>
    (Real.norm_eq_abs _ ▸ hm x hx : |f x| ≤ M).trans (le_max_right _ _)⟩

theorem compact_charge (hs : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hn : ∀ x ∈ S, 0 ≤ g x) (hz : ∀ x ∈ S, g x ≤ 0 → f x ≤ 0) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, f x ≤ ε+M*g x := by
  obtain ⟨δ,hδ,h⟩ := compact_slack hs hf hg hz he
  obtain ⟨M,hm,hb⟩ := compact_bound hs hf
  have hp : 0 < M := by linarith
  refine ⟨M/δ,by positivity,?_⟩
  intro x hx
  rcases le_total (g x) δ with h'|h'
  · exact (h _ hx h').trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn _ hx)))
  have h₁ := (le_abs_self (f x)).trans (hb _ hx)
  have h₂ := mul_le_mul_of_nonneg_left h' (show 0 ≤ M/δ by positivity)
  rw [div_mul_cancel₀ _ hδ.ne'] at h₂
  linarith

theorem compact_strict (hs : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hz : ∀ x ∈ S, g x ≤ 0 → f x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, g x ≤ δ → f x < 0 := by
  let T := S ∩ f ⁻¹' Ici 0
  have ht : IsCompact T := hs.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici) inter_subset_left
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx,hm⟩ := ht.exists_isMinOn hT (hg.mono inter_subset_left)
    have hp : 0 < g x := lt_of_not_ge (fun h => (hz _ hx.1 h).not_ge hx.2)
    refine ⟨g x/2,by positivity,?_⟩
    intro y hy h
    by_contra! htt
    have : g x ≤ g y := hm (show y ∈ T from ⟨hy,htt⟩)
    linarith
  · exact ⟨1,one_pos,fun y hy _ => lt_of_not_ge fun h => hT ⟨y,hy,h⟩⟩
end Compact

theorem near_box {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) (H : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ H*L → P x := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [small_mul H hr] with L hL x hx
  exact hb (show x ∈ closedBall (0:ℝ) r by simpa using hx.trans hL.le)

theorem near_square {P : Plane → Prop} (h : ∀ᶠ p in 𝓝 (0:Plane), P p) (H : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ x y : ℝ, |x| ≤ H*L → |y| ≤ H*L → P (x,y) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [small_mul H hr] with L hL x y hx hy
  exact hb (show (x,y) ∈ closedBall (0:Plane) r by
    simpa [mem_closedBall_zero_iff,norm_prod_le_iff] using And.intro (hx.trans hL.le) (hy.trans hL.le))

theorem near_coeff {f : ℝ → ℝ} (hf : ContinuousAt f 0) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ H*L → |f x-f 0| ≤ ε := by
  apply near_box
  have h := hf.eventually (Metric.ball_mem_nhds (f 0) he)
  filter_upwards [h] with x hx
  exact le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using hx)

end Switching.Two
