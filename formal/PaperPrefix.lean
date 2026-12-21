module
public import MCSSStatementBase

public import PaperSection

@[expose] public section

/-! A common prefix for every target in the ball. Exactly three
positive bang pieces remain to be chosen after that prefix. -/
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
variable {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def Prefix (w : ReturnWord F i) (T : ℝ) (N : ℕ) (r : ℝ) : Prop :=
  0 < w.trip.len ∧ w.trip.len+3 ≤ N+1 ∧
    ∀ b ∈ euclidean r, ∃ v : Trip F End (0,w.e,w.z) b,
      v.labels = [1,-1,1] ∧ w.trip.time+v.time < T

theorem Prefix.ball {w : ReturnWord F i} (h : Prefix w T q r) :
    euclidean r ⊆ reach F i.allows T q := by
  intro b hb
  obtain ⟨v,hv,ht⟩ := h.2.2 b hb
  have hl : v.len = 3 := by rw [← Trip.labels_length,hv]; rfl
  refine ⟨w.trip.append (v.castAlphabet i.end_ok),?_,?_,by simpa using ht⟩
  · rw [Trip.append_len,Trip.cast_len,hl]
    omega
  rw [Trip.append_len,Trip.cast_len,hl]
  exact h.2.1

theorem Realization.fill (p : Realization F G i k ν β d E N W V U₀ B K)
    (hs : SectionLaw ξ) (hc : ClosingLaw F ξ) (hk : 4 ≤ k)
    (hr : 0 < r) (hr' : r < d*Bstar ν k-E) (hδ : 0 < δ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ (T : ℝ) (q : ℕ), (2+δ)*L ≤ T → i.m*N L+3 ≤ (q:ℝ) →
      Prefix (U₀ L) T q (r*L^(2*k+1)) := by
  have he : ∀ᶠ L in 𝓝[>] 0, |(U₀ L).e| ≤ B*L^(2*k+1+1) :=
    p.matched.mono fun _ h => h.2.2.2.2.2.1
  obtain ⟨z,hz,hx⟩ := hs.depth (by omega : 0 < 2*k+1) he p.height
  rw [neg_sub] at hz
  have hcap := hc.cap (by omega : 5 < 2*k+1) he hz hr hr' (half_pos hδ)
  filter_upwards [small_pos,p.matched,hcap,hx,
    p.physical.eventually_lt_const (show 1 < 1+δ/4 by linarith)]
    with L hL h₀ h₁ h₂ h₃ T q hT hq
  obtain ⟨_,_,hl,hn,_⟩ := h₀
  refine ⟨hl,?_,?_⟩
  · have h : ((U₀ L).trip.len:ℝ)+3 ≤ (q:ℝ)+1 := by linarith only [hn,hq]
    exact_mod_cast h
  rw [h₂] at h₁
  intro b hb
  obtain ⟨v,hv,ht⟩ := h₁ b hb
  exact ⟨v,hv,by linarith only [hT,ht,(div_lt_iff₀ (show 0 < 2*L by positivity)).mp h₃]⟩

end Switching.Two.Paper
