module
public import MCSSStatementBase

public import PaperTour

@[expose] public section

/-! A fixed selection from actual interpolants. Subsequent limiting
arguments are uniform over all valid choices of the shooting roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}
  {W : ℝ → Trip (scalar F) i.allows 0 0}
  {P₀ : ∀ L, Tour F i X L (s₀ L) (Z L) → Prop}

structure Routes (F : Pair) (i : Kind) (k : ℕ) (β K : ℝ)
    (X s₀ : ℝ → ℝ) (Z : ℝ → Partition)
    (P₀ : ∀ L, Tour F i X L (s₀ L) (Z L) → Prop) : Prop where
  exists_tour : ∀ᶠ L in 𝓝[>] 0, ∃ W, P₀ L W
  fits : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] 0, ∀ W, P₀ L W → W.Fits k β K ε

def Selected (hx : X 0 = 0) (P₀ : ∀ L, Tour F i X L (s₀ L) (Z L) → Prop)
    (W : ℝ → Trip (scalar F) i.allows 0 0) : Prop :=
  ∀ᶠ L in 𝓝[>] 0, ∃ T, P₀ L T ∧ T.word hx = W L

theorem Routes.select (h : Routes F i k β K X s₀ Z P₀) (hx : X 0 = 0) :
    ∃ W, Selected hx P₀ W := by
  have ht (L : ℝ) : ∃ w, (∃ T, P₀ L T) → ∃ T, P₀ L T ∧ T.word hx = w := by
    by_cases hp : ∃ T, P₀ L T
    · obtain ⟨T,hT⟩ := hp
      exact ⟨T.word hx,fun _ => ⟨T,hT,rfl⟩⟩
    exact ⟨.nil _,fun he => False.elim (hp he)⟩
  choose W hw using ht
  exact ⟨W,h.exists_tour.mono fun L hL => hw L hL⟩

theorem Routes.errors (h : Routes F i k β K X s₀ Z P₀)
    (G₀ : Mesh X ψ f N s₀ Z C) {hx : X 0 = 0} (hs : Selected hx P₀ W)
    (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, Errors i k β K L ε (N L) X (Z L) (W L) := by
  filter_upwards [h.fits ε he,hs,G₀.grids,small_pos] with L hf h₁ h₂ hL
  obtain ⟨T,hT,ht⟩ := h₁
  rw [← ht]
  exact (hf T hT).errors hx hL h₂.2

structure Measured (k : ℕ) (β E ν : ℝ) (N : ℝ → ℕ)
    (W : ℝ → Trip (scalar F) i.allows 0 0) : Prop where
  count : ∀ᶠ L in 𝓝[>] 0, (W L).pieces i = N L+middleCount i
  clock : Tendsto (fun L => (W L).time/(2*L)) (𝓝[>] 0) (𝓝 1)
  high : Tendsto (fun L => (W L).amplitude k/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k))
  cost : Tendsto (fun L => β*(W L).energy/L^(2*k+1)) (𝓝[>] 0) (𝓝 E)

theorem transfer_limit {u v : ℝ → ℝ} (h : Tendsto v (𝓝[>] 0) (𝓝 z))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] 0, |u L-v L| ≤ ε) :
    Tendsto u (𝓝[>] 0) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε),he _ (half_pos hε)] with L h₁ h₂
  rw [Real.dist_eq] at h₁ ⊢
  exact (abs_sub_le _ (v L) _).trans_lt (by linarith)

theorem Routes.measured (h : Routes F i k β K X s₀ Z P₀)
    (G₀ : Mesh X ψ f N s₀ Z C) {hx : X 0 = 0} (hs : Selected hx P₀ W)
    {K₀ : ℝ} (R₀ : Reference X g ψ c ν r K₀) (hf : Density f)
    (hk : 4 ≤ k) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    Measured (i := i) k β (K/μ^i.power * expense ν i f) ν N W := by
  obtain ⟨h₁,h₂⟩ := G₀.summation R₀ hf hk hμ hN
  refine ⟨(h.errors G₀ hs one_pos).mono fun _ hw => hw.count,?_,?_,?_⟩
  · apply transfer_limit (tendsto_const_nhds (x := (1:ℝ)))
    exact fun _ he => (h.errors G₀ hs he).mono fun _ hw => hw.elapsed
  · apply transfer_limit h₂
    exact fun _ he => (h.errors G₀ hs he).mono fun _ hw => hw.high
  rw [show K/μ^i.power*expense ν i f = K*(expense ν i f/μ^i.power) by ring]
  apply transfer_limit (h₁.const_mul K)
  intro ε he
  filter_upwards [h.errors G₀ hs (show 0 < ε/5 by positivity)] with L hw
  exact hw.paid.trans_eq (by ring)

end Switching.Two.Paper
