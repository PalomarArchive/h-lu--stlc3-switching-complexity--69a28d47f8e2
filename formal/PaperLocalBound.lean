module
public import MCSSStatementBase

public import PaperRetainedMass

@[expose] public section

/-! The finite scalar inequality just before taking the lower limit.
All counts here are before selecting whole pieces. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection


theorem price_pos (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) : 0 < price c ν ν₁ β i := by
  rw [price_eq]
  exact div_pos (mul_pos D₀.signs.2.2.2.1 (sq_pos_of_ne_zero (lead_ne D₀ i))) (divisor_pos i)

theorem threshold (i : Kind) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (2*δ)^i.α ≤ ε/2 := by
  have h₀ : Continuous (fun x : ℝ => (2*x)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (by fun_prop)
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), (2*x)^i.α < ε/2 :=
    (h₀.continuousAt.continuousWithinAt).eventually
      (gt_mem_nhds (by simpa [Real.zero_rpow i.αpos.ne'] using half_pos he))
  obtain ⟨δ,hδ,h₁,h₂⟩ := (small_pos.and ((small_lt one_pos).and hh)).exists
  exact ⟨δ,hδ,h₁,h₂.le⟩

theorem Setup.bound (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (hD : 0 < D) (B : ℝ) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G i.allows a b}, Word J₀ D r L w → w.clock = L →
      (w.liveCount:ℝ)*L^(gamma k i) ≤ B →
      (1-ε)*price c ν ν₁ β i*(max 0 (w.normA i L-ε))^i.j ≤ w.scaledCost i β L ∧
      w.scaledCost i β L ≤ B^i.power*β*D := by
  obtain ⟨δ,hδ,hδ',h₁⟩ := threshold i he
  obtain ⟨ζ,hζ,h₂⟩ := P₀.aggregate D₀ i D hδ he he'
  have hp := price_pos D₀ i
  have hβ := D₀.signs.2.2.2.1
  have ht := sub_pos.mpr he'
  filter_upwards [small_pos,h₂,P₀.shortfall D₀ i hD B hδ hδ' hζ (half_pos he)]
    with L hL ha hb a b w W hc hq
  obtain ⟨h₃,h₄⟩ := ha W
  have h₅ := hb W hc hq
  have h₆ : L*max 0 (w.normA i L-ε) ≤ total (retained i g ψ ν δ ζ L) w := by
    rw [mul_max_of_nonneg _ _ hL.le,mul_zero]
    exact max_le h₃ ((mul_le_mul_of_nonneg_left (by linarith only [h₁]) hL.le).trans h₅)
  constructor
  · have h₇ := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hL.le (le_max_left _ _)) h₆ i.j)
      (show 0 ≤ (1-ε)*price c ν ν₁ β i*L^2 by positivity)).trans h₄
    rw [Trip.scaledCost,le_div_iff₀ (by positivity),pow_add L]
    rw [mul_pow L] at h₇
    linarith only [h₇]
  rw [w.cost_eq i β J₀.order hL]
  have h₇ := pow_le_pow_left₀
    (show 0 ≤ (w.liveCount:ℝ)*L^(gamma k i) by positivity) hq i.power
  rw [gamma_power k i hL] at h₇
  have h₈ : 0 ≤ w.normE k L :=
    div_nonneg (w.en_nonneg W.input) (pow_pos hL _).le
  have h₉ : w.normE k L ≤ D := (div_le_iff₀ (pow_pos hL _)).mpr W.paid
  rw [mul_assoc (B^i.power)]
  exact mul_le_mul h₇ (mul_le_mul_of_nonneg_left h₉ hβ.le) (mul_nonneg hβ.le h₈)
    ((show 0 ≤ (w.liveCount:ℝ)^i.power*L^(timePower k i) by positivity).trans h₇)

theorem shadow_word (J : Shape G k) (hr : 0 < r) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {α₀ : Alphabet} {z : ℝ} {w : Trip G α₀ 0 (0,0,z)}, Descent J L w →
      ∀ {p} {v : Trip (shadow G) α₀ 0 p}, Synchronized w v →
        Word J.comparison (J.cap+1) r L v ∧ v.clock = L := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨δ,hδ,h₀⟩ := short_stays (fun j => (J.comparison.smooth j).continuousAt)
    (lt_min hr J.comparison.pos)
  filter_upwards [small_mul 2 hδ,U.near_shadow one_pos] with L hl hh α₀ z w hw p v hp
  have he := hp.counts.1.symm.trans hw.time
  have hs := h₀ hw.pc v (by simpa using hδ.le) (he.le.trans hl.le)
  obtain ⟨hc,hx⟩ := v.half_clock J.comparison hw.pc (hs.imp fun _ h => h.trans (min_le_right _ _))
    hp.last.symm he
  exact ⟨⟨hw.pc,he.le,hs.imp (fun _ h => h.trans (min_le_left _ _)),hx,
    by linarith only [hw.energy,(abs_le.mp (hh hw hp).2).1]⟩,hc⟩

theorem same_norm {w : Trip G α₀ 0 p₀} {v : Trip (shadow G) α₀ 0 p}
    (hp : Synchronized w v) (i : Kind) (L : ℝ) :
    w.normA i L = v.normA i L := by
  unfold Trip.normA Trip.mass lowMoment
  rw [hp.horizontal (fun x => (|x|/L)^i.α)]

theorem synchronized_bound (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J : Shape (centered M ψ) k) (i : Kind) (B : ℝ) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip (centered M ψ) i.allows 0 (0,0,z)}, Descent J L w →
      (w.liveCount:ℝ)*L^(gamma k i) ≤ B →
      ∀ {p} {v : Trip (shadow (centered M ψ)) i.allows 0 p}, Synchronized w v →
      (1-ε)*price c ν ν₁ β i*(max 0 (w.normA i L-ε))^i.j ≤ v.scaledCost i β L ∧
      v.scaledCost i β L ≤ B^i.power*β*(J.cap+1) := by
  obtain ⟨K,r,P₀⟩ := setup N D₀ J
  filter_upwards [shadow_word J P₀.radius,P₀.bound D₀ i (add_pos J.cap_pos one_pos) B he he']
    with L hh hl z w hw hb p v hp
  obtain ⟨W,hc⟩ := hh hw hp
  rw [hp.counts.2.2] at hb
  rw [same_norm hp]
  exact hl W hc hb

open NegativeWords

theorem local_cost (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J : Shape (centered M ψ) k) {S : NegativeWords (centered M ψ) i}
    {Q : ℝ → ℝ} {E₀ : ℕ → ℝ} (hc : S.Converges Q)
    (hb : S.Bounded k) (hE : S.ScalarEnergy β E₀) :
    price c ν ν₁ β i*(moment Q i.α)^i.j ≤ liminf (S.cost E₀) atTop := by
  obtain ⟨B,_,hB⟩ := hb
  have hn : 0 ≤ moment Q i.α := ge_of_tendsto hc.low
    ((S.descents J).mono fun _ hw => (hw.normA i).1)
  let f := fun ε a : ℝ => (1-ε)*price c ν ν₁ β i*(max 0 (a-ε))^i.j
  have h₀ : Tendsto (fun ε => f ε (moment Q i.α)) (𝓝[>] 0) (𝓝 (f 0 (moment Q i.α))) :=
    (show Continuous (fun ε => f ε (moment Q i.α)) by unfold f; fun_prop).continuousWithinAt
  have he : f 0 (moment Q i.α) = price c ν ν₁ β i*(moment Q i.α)^i.j := by
    simp [f,max_eq_right hn]
  rw [← he]
  apply le_of_tendsto h₀
  filter_upwards [small_pos,small_lt one_pos] with ε hε hε'
  have h₁ : Tendsto (fun n => f ε ((S.trip n).normA i (S.L n))) atTop (𝓝 (f ε (moment Q i.α))) :=
    ((show Continuous (f ε) by unfold f; fun_prop).tendsto _).comp hc.low
  apply scaled_liminf (M := B^i.power*β*(J.cap+1)) h₁
  intro η hη
  filter_upwards [hB,hE,S.descents J,S.small.eventually (synchronized_bound N D₀ J i B hε hε')]
    with n hn' hE' hw hl
  obtain ⟨p,v,hp,hv⟩ := hE'
  have hq : ((S.trip n).liveCount:ℝ)*(S.L n)^(gamma k i) ≤ B :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (S.trip n).live_le)
      (Real.rpow_nonneg hw.pos.le _)).trans hn'
  obtain ⟨h₂,h₃⟩ := hl hw hq hp
  rw [cost,hv,hp.counts.2.2]
  exact ⟨h₂.trans (le_add_of_nonneg_right hη.le),h₃.trans (le_add_of_nonneg_right hη.le)⟩

theorem estimate (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    {J : Shape (centered M ψ) k} (A : Jet J) (i : Kind) (hβ : A.β = β)
    (hK : A.K i = price c ν ν₁ β i) : LocalEstimate A i := by
  intro S Q hs hb E₀ hE
  rw [hβ] at hE
  rw [hK]
  exact local_cost N D₀ J hs hb hE

end Selection

end Switching.Two.Paper
