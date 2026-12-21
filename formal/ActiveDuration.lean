module
public import MCSSStatementBase

public import ReferenceClock
public import PaperSimpleResults

@[expose] public section

/-! The length L of the true normalized word and the prescribed
mesh length L₀ in Sections 3, 5 and 6. -/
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

theorem PinnedArc.calibrated (l : PinnedArc J g ψ X P L O n w) (hG : Grid f a b n w) :
    Calibrated .interval (L*(b-a)) (l.chain hG).word := by
  apply Calibrated.chain _ hG
  intro j hj
  exact ⟨(l.leg j hj).balance,fun h => by cases h⟩

theorem Sampled.calibrated (h : Sampled G g ψ f N k c ν ν₁ i W) :
    ∀ᶠ L₀ in 𝓝[>] 0, Calibrated i L₀ (W L₀) := by
  cases i with
  | ends =>
    obtain ⟨X,r,K,R,s₀,Z,C,_,d,_,U,hU,h⟩ := h
    filter_upwards [small_pos,hU,h] with L₀ hL h₁ h₂
    obtain ⟨v,⟨hv,l,r,hl,hr⟩,he⟩ := h₁
    have hh := v.calibrated R.zero hL (by rw [hl]; exact l.calibrated hv.left)
      (by rw [hr]; exact r.calibrated hv.right)
    rw [he] at hh
    have hc : (W L₀).clock = (U L₀).clock := h₂.2.2.2 _
    exact ⟨h₂.1.trans (by rw [hc]; exact hh.time),fun _ => hc.trans (hh.fixed rfl)⟩
  | interval =>
    obtain ⟨J,A,_,_,X,r,K,R,s₀,Z,C,_,P,_,h⟩ := h
    filter_upwards [small_pos,h] with L₀ hL h₁
    obtain ⟨v,⟨hv,l,r,hl,hr⟩,he⟩ := h₁
    rw [← he]
    exact v.calibrated R.zero hL (by rw [hl]; exact l.calibrated hv.left)
      (by rw [hr]; exact r.calibrated hv.right)

theorem Simple.calibrated (h : Simple G g ψ N k c ν ν₁ i W) :
    ∀ᶠ L₀ in 𝓝[>] 0, Calibrated i L₀ (W L₀) := by
  cases i with
  | ends =>
    exact Sampled.calibrated (f := uniformDensity) (g := g) (ψ := ψ)
      (N := N) (k := k) (c := c) (ν := ν) (ν₁ := ν₁) h
  | interval =>
    obtain ⟨J,_,X,r,K,R,s₀,Z,C,_,P,_,h⟩ := h
    filter_upwards [small_pos,h] with L₀ hL h₁
    obtain ⟨v,⟨hv,l,r,hl,hr⟩,he⟩ := h₁
    rw [← he]
    exact v.calibrated R.zero hL (by rw [hl]; exact l.calibrated hv.left)
      (by rw [hr]; exact r.calibrated hv.right)

lemma paired_clock {P : State → State → Prop} {D : Alphabet} {a b a' b' : State}
    {v : Trip F D a b} {u : Trip G D a' b'} (h : Trip.Paired P v u) :
    v.clock = u.clock := by
  induction h with
  | nil => rfl
  | cons ht _ _ ih => rw [Trip.clock_cons,Trip.clock_cons,ht,ih]

theorem Realization.active_time (h : Realization F G i k ν β d E N W V U₀ B K)
    (hc : ∀ᶠ L₀ in 𝓝[>] 0, Calibrated i L₀ (W L₀)) :
    (∀ᶠ L₀ in 𝓝[>] 0, (V L₀).trip.clock = (W L₀).clock ∧
      (V L₀).trip.clock = (V L₀).trip.time/2 ∧
      (i = .ends → (V L₀).trip.clock = L₀)) ∧
    Tendsto (fun L₀ => (V L₀).trip.clock/L₀) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun L₀ => (U₀ L₀).trip.time/(2*L₀)) (𝓝[>] 0) (𝓝 1) := by
  have hh : ∀ᶠ L₀ in 𝓝[>] 0, (V L₀).trip.clock = (W L₀).clock := by
    filter_upwards [h.matched] with L₀ hv
    obtain ⟨_,_,hl,hr⟩ := hv.1
    exact (paired_clock hr).trans (paired_clock hl).symm
  refine ⟨?_,h.sampled.clock.congr' ?_,h.physical⟩
  · filter_upwards [h.matched,hc,hh] with L₀ hv hc hh
    rw [hh,← hv.1.counts.1,hc.time]
    exact ⟨rfl,by simp,hc.fixed⟩
  filter_upwards [hc,hh] with L₀ hc hh
  rw [hh,hc.time,sub_self,sub_zero]
  ring

end Switching.Two.Paper
