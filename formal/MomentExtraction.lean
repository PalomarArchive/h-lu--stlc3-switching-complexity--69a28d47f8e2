module
public import MCSSStatementBase

public import MomentBalance

@[expose] public section

/-! Extract a nonzero finite limit of q L^γ at bounded budgets
and pass the height identity to the limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

namespace NegativeWords

theorem scale_lower (S : NegativeWords F i) (J : Shape F k) (h : ScaleLaw F k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ S.countScale k n := by
  obtain ⟨δ,hδ,hh⟩ := h
  refine ⟨δ^((i.power:ℝ)⁻¹),Real.rpow_pos_of_pos hδ _,?_⟩
  filter_upwards [S.descents J,S.small.eventually hh] with n hw h₁
  obtain ⟨r,hr⟩ := (S.trip n).hasPeak J i.pc hw.safe
  have h₂ := (h₁ _ (S.neg n) (S.time n) r hr).2.2.2.2
  have hL := hw.pos
  unfold countScale
  apply le_of_pow_le_pow_left₀ (kind_pos i).ne' (by positivity)
  rwa [Real.rpow_inv_natCast_pow hδ.le (kind_pos i).ne']

theorem Bounded.scale_subseq (hb : S.Bounded k) (J : Shape F k) (h : ScaleLaw F k i) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ μ : ℝ, 0 < μ ∧
      Tendsto ((S.sub hσ).countScale k) atTop (𝓝 μ) := by
  obtain ⟨δ,hδ,hh⟩ := S.scale_lower J h
  obtain ⟨H,_,hH⟩ := hb
  have hu : ∀ᶠ n in atTop, S.countScale k n ∈ Icc δ H := by
    filter_upwards [hh,hH,S.small.eventually small_pos] with n h₀ h₁ h₂
    refine ⟨h₀,le_trans ?_ h₁⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (S.trip n).live_le)
      (Real.rpow_nonneg h₂.le _)
  obtain ⟨μ,hμ,σ,hσ,hσ'⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  exact ⟨σ,hσ,μ,hδ.trans_le hμ.1,hσ'⟩

theorem Converges.equilibrium (hc : S.Converges Q) (hE : S.ScalarEnergy β E)
    (J : Shape F k) (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d)
    (hz : Tendsto (S.depthScale k) atTop (𝓝 z)) :
    0 ≤ z ∧ z ≤ d*highMomentLimit Q k ∧
      Tendsto (S.energyScale k E) atTop (𝓝 (d*highMomentLimit Q k-z)) := by
  have ha := hc.depth_add hE J h hβ hd
  obtain ⟨_,_,hh⟩ := hE.balance J h hβ
  refine ⟨ge_of_tendsto hz (hh.mono fun _ h => h.1.le),
    le_of_tendsto_of_tendsto hz ha (hh.mono fun _ h => le_add_of_nonneg_right h.2.1),?_⟩
  simpa only [add_sub_cancel_left] using ha.sub hz

/-- Local scalar estimates can be established by either the active-time
selection argument or a direct estimate for the centered coordinates. -/
def LocalEstimate (A : Jet J) (i : Kind) : Prop :=
  ∀ {S : NegativeWords F i} {Q : ℝ → ℝ}, S.Converges Q → S.Bounded k →
    ∀ {E}, S.ScalarEnergy A.β E →
      A.K i*(moment Q i.α)^i.j ≤ liminf (S.cost E) atTop

theorem direct_estimate (A : Jet J) (i : Kind) : LocalEstimate A i :=
  fun {_ _} h hb {_} he => h.scalar_cost A hb he

theorem Converges.priced_from (hc : S.Converges Q) (A : Jet J) (p : LocalEstimate A i) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hz : Tendsto (S.depthScale k) atTop (𝓝 z))
    (hμ : Tendsto (S.countScale k) atTop (𝓝 μ)) :
    0 ≤ z ∧ A.K i*(NegativeWords.moment Q i.α)^i.j ≤
      μ^i.power*(A.d*highMomentLimit Q k-z) := by
  obtain ⟨E,hE⟩ := S.scalar_exists J A.β
  obtain ⟨hz',_,he⟩ := hc.equilibrium hE J h A.βpos A.dpos hz
  have h₀ := p hc hb hE
  have h₁ : Tendsto (S.cost E) atTop (𝓝 (μ^i.power*(A.d*highMomentLimit Q k-z))) :=
    ((hμ.pow i.power).mul he).congr' ((S.scaled_cost J.order E).mono fun _ h => h.symm)
  exact ⟨hz',h₀.trans_eq h₁.liminf_eq⟩

theorem Converges.priced (hc : S.Converges Q) (A : Jet J) (h : Key F k A.β A.d)
    (hb : S.Bounded k) (hz : Tendsto (S.depthScale k) atTop (𝓝 z))
    (hμ : Tendsto (S.countScale k) atTop (𝓝 μ)) :
    0 ≤ z ∧ A.K i*(NegativeWords.moment Q i.α)^i.j ≤
      μ^i.power*(A.d*highMomentLimit Q k-z) :=
  hc.priced_from A (direct_estimate A i) h hb hz hμ

end NegativeWords

end Switching.Two
