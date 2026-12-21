module
public import MCSSStatementBase

public import SharpUniform

@[expose] public section

/-! Statement in the original coordinates with explicit alphabets and
exponents. The last clause strengthens the individual limits to an
estimate uniform in the integer budget. -/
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


structure SharpLaw (F : Pair) (C : Alphabet) (γ : ℝ) (P p : ℕ) (R₀ C₀ : ℝ) : Prop where
  depth : 0 < R₀
  threshold : 0 < C₀
  minimum_mem : ∀ T : ℝ, 0 < T → (0:State) ∈ interior (reach F C T (minimum F C T))
  switches : Tendsto (fun T : ℝ => (minimum F C T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C₀)
  ratio : Tendsto (fun T : ℝ => (minimum F C T:ℝ)/(C₀*T^(-γ))) (𝓝[>] 0) (𝓝 1)
  miss : ∀ x : ℝ, x < C₀ → ∀ n : ℝ → ℕ,
    Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
      ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F C T (n T)
  recovery : ∀ x y r : ℝ, C₀ < x → x < y → 0 < r → r < radiusProfile R₀ C₀ p x →
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^γ → euclidean (r*T^P) ⊆ reach F C T N
  finite : ∀ x : ℝ, ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
    Tendsto (fun T => radius F C T (n T)/T^P) (𝓝[>] 0) (𝓝 (radiusProfile R₀ C₀ p x))
  infinite : ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) atTop →
    Tendsto (fun T => radius F C T (n T)/T^P) (𝓝[>] 0) (𝓝 R₀)
  unrestricted : Tendsto (fun T => fullRadius F C T/T^P) (𝓝[>] 0) (𝓝 R₀)
  bounded : ∀ᶠ T in 𝓝[>] 0, BddAbove (radii (allReach F C T)) ∧
    ∀ N : ℕ, BddAbove (radii (reach F C T N))
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
    |radius F C T N/T^P-radiusProfile R₀ C₀ p ((N:ℝ)*T^γ)| < ε

theorem SharpBounds.law (h : SharpBounds F k i R₀ C₀) :
    SharpLaw F i.allows (gamma k i) (2*k+1) i.power R₀ C₀ := by
  refine ⟨h.depth_pos,h.threshold_pos,fun _ hT => h.sufficient.minimum_mem hT,
    h.switch_limit,?_,fun _ hx _ hn => h.miss hx hn,
    fun _ _ _ hx hy hr hr' => h.lower hx hy hr hr',
    fun _ n => h.finite_law n,h.infinite_law,h.unrestricted_law,?_,fun _ he => h.uniform he⟩
  · have ht := h.switch_limit.div_const C₀
    rw [div_self h.threshold_pos.ne'] at ht
    apply ht.congr'
    filter_upwards [small_pos] with T hT
    rw [Real.rpow_neg hT.le,← div_eq_mul_inv,div_div_eq_mul_div]
  · filter_upwards [h.upper.2.2.2.2 _ one_pos] with T hT
    exact ⟨hT.1,fun N => (hT.2.2 N).1⟩

theorem Chart.sharp_law (H : Chart G F) (A : Jet J) (i : Kind) (ht : Tangent H.out) :
    SharpLaw G i.allows (gamma k i) (2*k+1) i.power A.depth (A.threshold i) :=
  (H.sharp_bounds A i ht).law

namespace SharpLaw
variable {γ : ℝ} {P : ℕ} (h : SharpLaw F C γ P p R₀ C₀)
include h

theorem zero (n : ℝ → ℕ) (hn : Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => radius F C T (n T)/T^P) (𝓝[>] 0) (𝓝 0) := by
  simpa only [profile_below h.threshold.le] using h.finite 0 n hn

theorem positive (hx : 0 < x) (n : ℝ → ℕ)
    (hn : Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun T => radius F C T (n T)/T^P) (𝓝[>] 0) (𝓝 (R₀*max 0 (1-(C₀/x)^p))) := by
  simpa only [profile_pos_formula hx] using h.finite x n hn
end SharpLaw

end Switching.Two
