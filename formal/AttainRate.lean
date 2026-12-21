module
public import MCSSStatementBase

public import AttainRound

@[expose] public section

/-! Approximate attainability with a count and a potential-adjusted cost.
The starting vertical allowance is arbitrary, so adjacent blocks compose
without restarting the trajectory at zero height. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


def Rate (A : Jet J) (i : Kind) (x y count price : ℝ) : Prop :=
  ∀ W : ℝ, 0 < W → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ R in 𝓝[>] 0, ∀ a : State, a.1 = x*R → a.2.1 = 0 → |a.2.2| ≤ W*R^(2*k+1) →
      ∃ (b : State) (w : Trip F i.allows a b),
        b.1 = y*R ∧ b.2.1 = 0 ∧ |b.2.2| ≤ B*R^(2*k+1) ∧
        w.time ≤ ((y-x)/J.v 0+ε)*R ∧ (w.len:ℝ)*R^(gamma k i) ≤ count+ε ∧
        A.inc a b ≤ (price+ε)*R^(2*k+1)

namespace Rate

theorem refl (A : Jet J) (i : Kind) (x : ℝ) : Rate A i x x 0 0 := by
  intro W hW ε hε
  refine ⟨W,hW,?_⟩
  filter_upwards [small_pos] with R hR a hx he hw
  exact ⟨a,.nil a,hx,he,hw,by simp [Trip.time,mul_nonneg hε.le hR.le],
    by simp [Trip.len,hε.le],by simp [Jet.inc,mul_nonneg hε.le (pow_pos hR _).le]⟩

theorem add (h₀ : Rate A i x₀ x₁ m₀ Z₀) (h₁ : Rate A i x₁ x₂ m₁ Z₁) :
    Rate A i x₀ x₂ (m₀+m₁) (Z₀+Z₁) := by
  intro W hW ε hε
  obtain ⟨B,hB,hb⟩ := h₀ W hW (ε/2) (by positivity)
  obtain ⟨D,hD,hd⟩ := h₁ B hB (ε/2) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [hb,hd] with R h₁' h₂' a hx he hw
  obtain ⟨b,w,hy,hb,hw',ht,hn,hz⟩ := h₁' a hx he hw
  obtain ⟨c,v,hc,he',hw'',ht',hn',hz'⟩ := h₂' b hy hb hw'
  refine ⟨c,w.append v,hc,he',hw'',?_,?_,?_⟩
  · rw [Trip.append_time]
    rw [div_eq_mul_inv] at ht ht' ⊢
    linarith only [ht,ht']
  · rw [Trip.append_len,Nat.cast_add]; linarith only [hn,hn']
  · rw [← A.inc_add a b c]; linarith only [hz,hz']

theorem limit (h : ∀ ε : ℝ, 0 < ε → ∃ m Z : ℝ, Rate A i x y m Z ∧
    m ≤ m₀+ε ∧ Z ≤ Z₀+ε) : Rate A i x y m₀ Z₀ := by
  intro W hW ε hε
  have hd := half_pos hε
  obtain ⟨m,Z,hm,hn,hz⟩ := h _ hd
  obtain ⟨B,hB,hb⟩ := hm W hW _ hd
  refine ⟨B,hB,?_⟩
  filter_upwards [small_pos,hb] with R hR hh a hx he hw
  obtain ⟨b,w,hy,he',hw',ht,hn',hz'⟩ := hh a hx he hw
  exact ⟨b,w,hy,he',hw',ht.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le),
    by linarith only [hn,hn'],hz'.trans (mul_le_mul_of_nonneg_right (by linarith)
      (pow_pos hR _).le)⟩

theorem mono (h : Rate A i x y m₀ Z₀) (hm : m₀ ≤ m₁) (hz : Z₀ ≤ Z₁) :
    Rate A i x y m₁ Z₁ :=
  limit fun _ he => ⟨_,_,h,hm.trans (le_add_of_nonneg_right he.le),
    hz.trans (le_add_of_nonneg_right he.le)⟩
end Rate

theorem Jet.fees (A : Jet J) (i : Kind) (hH : 0 < H) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ}, Grid i k H R d → ∀ a b : State,
      A.fee i H R d*(A.penalty i d a+A.penalty i d b) ≤ ε*R^(2*k+1) := by
  have hp : 0 < 2*A.border i H := by
    have := A.boundary_pos i; unfold border; positivity
  filter_upwards [small_pos,Grid.scaled i J.order H hp he] with R hR hh d hg a b
  apply (mul_le_mul_of_nonneg_left
    (show A.penalty i d a+A.penalty i d b ≤ 2 by
      linarith only [(A.penalty_mem i d a).2,(A.penalty_mem i d b).2])
    (A.fee_nonneg i H R hg.pos)).trans
  rw [fee,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (hh hg) (pow_pos hR (2*k)).le]

theorem Mesh.estimate {n : ℕ} {w : Trip F i.allows a b}
    (h : Mesh A i H R d r η n w) (hl : 0 < l) (hR : 0 < R)
    (hn : (n:ℝ)*d = l*R) (hg : R^2*d^i.power ≤ (ρ^i.power)⁻¹*R^(2*k))
    (hf : A.fee i H R d*(A.penalty i d a+A.penalty i d b) ≤ ε*R^(2*k+1)) :
    A.inc a b ≤ (A.initialCost i*r^2*l/ρ^i.power+A.loss i H*η*l+ε)*R^(2*k+1) := by
  have hi := A.initial_pos i
  have h₁ := h.cost
  rw [hn,Jet.unitCost] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hg (show 0 ≤ A.initialCost i*r^2*l*R by positivity)
  rw [div_eq_mul_inv,pow_succ R (2*k)]
  rw [pow_succ R (2*k)] at hf
  linarith only [h₁,h₂,hf]

end Switching.Two
