module
public import MCSSStatementBase

public import SharpBounds

@[expose] public section

/-! Uniform control of the scaled inradius for budgets in a compact interval.
For each reference value choose a fixed slightly larger budget to apply
the obstruction, and a fixed slightly smaller one for attainment. -/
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

theorem local_upper (hx : 0 ≤ x) (he : 0 < ε) :
    ∀ᶠ p : Plane in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, ∀ N : ℕ, (N:ℝ)*p.1^(gamma k i) = p.2 →
      radius F i.allows p.1 N/p.1^(2*k+1) < radiusProfile R₀ C₀ i.power p.2+ε := by
  let f := radiusProfile R₀ C₀ i.power
  have hf : Continuous f := profile_cont h.threshold_pos
  have h₁ : ∀ᶠ y in 𝓝[>] x, x < y ∧ f y < f x+ε/3 :=
    (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      ((hf.continuousAt.eventually (gt_mem_nhds (by linarith : f x < f x+ε/3))).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨y,hy,hy'⟩ := h₁.exists
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  have h₂ := h.upper.2.2.2.1 z y (ε/3) (hx.trans hz.le) hz' (by positivity)
  have h₃ := (eventually_lt_nhds hz).and
    (hf.continuousAt.eventually (lt_mem_nhds (by linarith : f x-ε/3 < f x)))
  filter_upwards [h₂.prod_mk h₃] with p h₄ N hN
  have hu := h₄.1 N (hN.le.trans h₄.2.1.le)
  change radius F i.allows p.1 N/p.1^(2*k+1) ≤ f y+ε/3 at hu
  change _ < f p.2+ε
  linarith only [hu,hy',h₄.2.2,he]

theorem local_lower (x : ℝ) (he : 0 < ε) :
    ∀ᶠ p : Plane in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, ∀ N : ℕ, (N:ℝ)*p.1^(gamma k i) = p.2 →
      radiusProfile R₀ C₀ i.power p.2-ε < radius F i.allows p.1 N/p.1^(2*k+1) := by
  let f := radiusProfile R₀ C₀ i.power
  have hf : Continuous f := profile_cont h.threshold_pos
  have hc := hf.continuousAt.eventually (gt_mem_nhds (by linarith : f x < f x+ε/2))
  change ∀ᶠ p : Plane in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, ∀ N : ℕ, (N:ℝ)*p.1^(gamma k i) = p.2 →
    f p.2-ε < _
  rcases le_or_gt x C₀ with hx|hx
  · have h₀ := small_pos.and (h.upper.2.2.2.2 _ one_pos)
    filter_upwards [h₀.prod_mk hc] with p h₁ N _
    have hn : 0 ≤ radius F i.allows p.1 N/p.1^(2*k+1) :=
      div_nonneg (inradius_nonneg (h₁.1.2.2.2 N).1) (pow_pos h₁.1.1 _).le
    have h₂ : f x = 0 := profile_below hx
    linarith only [h₁.2,h₂,he,hn]
  have h₀ : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo C₀ x ∧ f x-ε/2 < f y :=
    (show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo C₀ x from Ioo_mem_nhdsLT hx).and
      ((hf.continuousAt.eventually (lt_mem_nhds (by linarith : f x-ε/2 < f x))).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨y,⟨hy,hy'⟩,hf'⟩ := h₀.exists
  obtain ⟨z,hz,hz'⟩ := exists_between hy'
  have hp := profile_positive h.depth_pos h.threshold_pos (kind_pos i) hy
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hp hf')
  have h₁ := h.radius_lower hy hz ((le_max_left _ _).trans_lt hr) hr'
  filter_upwards [h₁.prod_mk ((eventually_gt_nhds hz').and hc)] with p h₂ N hN
  apply lt_of_lt_of_le _ (h₂.1 N (h₂.2.1.le.trans hN.ge))
  linarith only [h₂.2.2,(le_max_right _ _).trans_lt hr]

theorem compact_estimate (L : ℝ) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, (N:ℝ)*T^(gamma k i) ≤ L →
      |radius F i.allows T N/T^(2*k+1)-radiusProfile R₀ C₀ i.power ((N:ℝ)*T^(gamma k i))| < ε := by
  have ht : ∀ᶠ p : Plane in (𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ (Icc (0:ℝ) L), ∀ N : ℕ,
      (N:ℝ)*p.1^(gamma k i) = p.2 →
      |radius F i.allows p.1 N/p.1^(2*k+1)-radiusProfile R₀ C₀ i.power p.2| < ε := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro x hx
    filter_upwards [h.local_lower x he,h.local_upper hx.1 he] with p hl hu N hn
    rw [abs_lt]
    constructor <;> linarith only [hl N hn,hu N hn]
  filter_upwards [small_pos,ht.curry] with T hT h₁ N hn
  exact h₁.self_of_nhdsSet _ ⟨mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hT _).le,hn⟩ N rfl
end SharpBounds

end Switching.Two
