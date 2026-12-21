module
public import MCSSStatementBase

public import AttainFill

@[expose] public section

/-! Two-sided sharp bounds. The minimum is over integer switch budgets
with a genuine neighborhood in the reachable set. -/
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


structure SharpBounds (F : Pair) (k : ℕ) (i : Kind) (r c : ℝ) : Prop where
  order : 4 ≤ k
  sufficient : Sufficient F k i
  upper : SharpUpper F k i r c
  lower : ∀ {x y a : ℝ}, c < x → x < y → 0 < a → a < radiusProfile r c i.power x →
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^(gamma k i) →
      euclidean (a*T^(2*k+1)) ⊆ reach F i.allows T N

theorem Chart.sharp_bounds (H : Chart G F) (A : Jet J) (i : Kind) (ht : Tangent H.out) :
    SharpBounds G k i A.depth (A.threshold i) :=
  ⟨J.order,H.sufficient J i,H.sharp_upper A i,
    fun hx hy ha h => H.budget_lower A i ht hx hy ha h⟩

theorem profile_positive (hr : 0 < R₀) (hc : 0 < C₀) (hp : 0 < p) (hx : C₀ < x) :
    0 < radiusProfile R₀ C₀ p x := by
  have hx' := hc.trans hx
  rw [profile_pos_formula hx']
  have h := pow_lt_one₀ (div_pos hc hx').le ((div_lt_one hx').mpr hx) hp.ne'
  exact mul_pos hr ((sub_pos.mpr h).trans_le (le_max_right _ _))

theorem profile_top (R₀ C₀ : ℝ) (hp : 0 < p) :
    Tendsto (radiusProfile R₀ C₀ p) atTop (𝓝 R₀) := by
  have h : Tendsto (fun x : ℝ => C₀/x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C₀)).mul tendsto_inv_atTop_zero
  have h₁ := (tendsto_const_nhds (x := R₀)).mul ((tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := (1:ℝ))).sub (h.pow p)))
  rw [zero_pow hp.ne',sub_zero,max_eq_right zero_le_one,mul_one] at h₁
  exact h₁.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => (profile_pos_formula hx).symm)

namespace SharpBounds
variable (h : SharpBounds F k i R₀ C₀)
include h

theorem depth_pos : 0 < R₀ := h.upper.1
theorem threshold_pos : 0 < C₀ := h.upper.2.1

theorem radius_lower (hx : C₀ < x) (hy : x < y)
    (hr : 0 < r) (hr' : r < radiusProfile R₀ C₀ i.power x) :
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^(gamma k i) →
      r ≤ radius F i.allows T N/T^(2*k+1) := by
  filter_upwards [small_pos,h.upper.2.2.2.2 _ one_pos,h.lower hx hy hr hr']
    with T hT hu hl N hn
  rw [le_div_iff₀ (pow_pos hT _)]
  exact inradius_ge (hu.2.2 N).1 (mul_pos hr (pow_pos hT _)) (hl _ hn)

theorem miss {n : ℝ → ℕ} (hx : x < C₀)
    (hn : Tendsto (fun T : ℝ => (n T:ℝ)*T^(gamma k i)) (𝓝[>] 0) (𝓝 x)) :
    ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F i.allows T (n T) := by
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt h.threshold_pos hx)
  filter_upwards [hn.eventually_lt_const (lt_of_le_of_lt (le_max_right _ _) hy),
    h.upper.2.2.1 y (lt_of_le_of_lt (le_max_left _ _) hy).le hy']
    with T ht hu
  exact hu _ ht.le

theorem switch_limit :
    Tendsto (fun T : ℝ => (minimum F i.allows T:ℝ)*T^(gamma k i)) (𝓝[>] 0) (𝓝 C₀) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt h.threshold_pos hx)
    filter_upwards [small_pos,h.upper.2.2.1 y (lt_of_le_of_lt (le_max_left _ _) hy).le hy']
      with T hT hu
    obtain ⟨z,hz,hm⟩ := interior_axis (h.sufficient.minimum_mem hT)
    exact (lt_of_le_of_lt (le_max_right _ _) hy).trans
      (lt_of_not_ge fun hN => hu _ hN z hz hm)
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    obtain ⟨z,hz,hz'⟩ := exists_between hy
    have hp := profile_positive h.depth_pos h.threshold_pos (kind_pos i) hz
    obtain ⟨r,hr,hr'⟩ := exists_between hp
    filter_upwards [small_pos,h.lower hz hz' hr hr',
      (small_gamma h.order i).eventually (gt_mem_nhds (sub_pos.mpr hy'))] with T hT hl hg
    have ht := Real.rpow_pos_of_pos hT (gamma k i)
    have hN : y ≤ (⌈y/T^(gamma k i)⌉₊:ℝ)*T^(gamma k i) :=
      (div_le_iff₀ ht).mp (Nat.le_ceil _)
    have hm := minimum_le (ball_interior (mul_pos hr (pow_pos hT _)) (hl _ hN))
    have hy₀ := h.threshold_pos.trans hy
    have hu := Nat.ceil_lt_add_one (div_pos hy₀ ht).le
    have h₁ := mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.cast_le.mpr hm) hu) ht
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h₁
    linarith only [h₁,hg]
end SharpBounds

end Switching.Two
