module
public import MCSSStatementBase

public import SharpJensen

@[expose] public section

/-! Scale the summed local costs. Q can exceed the actual number of
active arcs, so only an upper bound on the counted budget is used. -/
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


namespace Trip
variable {w : Trip F C 0 (0,0,z)}
theorem mass_eq (w : Trip F C a b) (i : Kind) (hL : 0 < L) :
    w.mass i L = L*w.normA i L := w.low_scale i hL

theorem energy_eq (w : Trip F C a b) (k : ℕ) (hL : 0 < L) :
    w.energy = L^(2*k+1)*w.normE k L :=
  (mul_div_cancel₀ _ (pow_pos hL (2*k+1)).ne').symm
end Trip

namespace Jet
variable (A : Jet J)

theorem norm_cost (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.liveCount:ℝ) ≤ Q →
      (1-ε)*A.K i*(max 0 (w.normA i L-2*ε))^i.j ≤
        Q^i.power*L^(timePower k i)*(A.β*w.normE k L+2*ε) := by
  filter_upwards [A.aggregate i he he'] with L h z w hw Q hQ hn
  have hL := hw.pos
  have h₁ := h hw Q hQ hn
  have h₂ : max 0 (w.mass i L-ε*w.time) = L*max 0 (w.normA i L-2*ε) := by
    rw [hw.time,w.mass_eq i hL,mul_max_of_nonneg _ _ hL.le,mul_zero]
    congr 1; ring
  have h₃ : A.β*w.energy+ε*w.time*L^(2*k) =
      L^(i.j+2)*L^(timePower k i)*(A.β*w.normE k L+2*ε) := by
    rw [← pow_add,i.scale_eq J.order,hw.time,w.energy_eq k hL,pow_succ]; ring
  rw [h₂,h₃,mul_pow L] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos hL (i.j+2))
  rw [pow_add L] at h₁ ⊢
  linarith only [h₁]

theorem live_estimate (i : Kind) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.liveCount:ℝ) ≤ Q →
      Q^i.power*L^(timePower k i) ≤ M →
      A.K i*(w.normA i L)^i.j ≤ Q^i.power*L^(timePower k i)*(A.β*w.normE k L)+ε := by
  let S := Icc (0:ℝ) (J.cap^i.α) ×ˢ Icc (0:ℝ) 1
  let f := fun q : Plane => A.K i*q.1^i.j-(1-q.2)*A.K i*(max 0 (q.1-2*q.2))^i.j+M*(2*q.2)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ (q : Plane) (hq : q ∈ S) (h : q.2 ≤ 0) : f q ≤ 0 := by
    have h' := le_antisymm h hq.2.1
    simp [f,h',max_eq_right hq.1.1]
  obtain ⟨δ,hδ,h⟩ := compact_slack hs hf.continuousOn continuous_snd.continuousOn h₀ he
  let η := min δ (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [A.norm_cost i hη hη'] with L hl z w hw Q hQ hn hB
  have h₁ := hl hw Q hQ hn
  have h₃ := mul_le_mul_of_nonneg_right hB (show 0 ≤ 2*η by positivity)
  have h₂ := h (w.normA i L,η) ⟨hw.normA i,hη.le,hη'.le⟩ (min_le_left _ _)
  simp only [f] at h₂
  linarith only [h₁,h₂,h₃]

theorem local_estimate (i : Kind) (M : ℝ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.pieces i:ℝ) ≤ Q →
      Q^i.power*L^(timePower k i) ≤ M →
      A.K i*(w.normA i L)^i.j ≤ M*(A.β*w.normE k L)+ε := by
  filter_upwards [A.live_estimate i M he] with L hl z w hw Q hQ hn hB
  have h := (Nat.cast_le.mpr (Trip.live_pieces i w)).trans hn
  exact (hl hw Q hQ h hB).trans (add_le_add
    (mul_le_mul_of_nonneg_right hB (mul_nonneg A.βpos.le hw.normE.1)) le_rfl)

def yieldRate (i : Kind) (M : ℝ) := A.d-A.K i*(Astar J.ν i)^i.j/(M*Bstar J.ν k)

theorem yield_bound (i : Kind) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} {w : Trip F i.allows 0 (0,0,z)},
      Descent J L w → ∀ Q : ℝ, 0 < Q → (w.pieces i:ℝ) ≤ Q →
      Q^i.power*L^(timePower k i) ≤ M →
      -z/L^(2*k+1) ≤ A.yieldRate i M * w.normB k L+ε := by
  have hp := Bstar_pos J.νpos k
  have hk := A.Kpos i
  let δ := ε/3*M
  let η := δ*Bstar J.ν k/A.K i
  have hδ : 0 < δ := by unfold δ; positivity
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [A.local_estimate i M hδ,J.moments i hη,A.height (show 0 < ε/3 by positivity)]
    with L h₁ h₂ h₃ z w hw Q hQ hn hB
  have h₄ := mul_le_mul_of_nonneg_left (h₁ hw Q hQ hn hB) hp.le
  have h₅ := mul_le_mul_of_nonneg_left (h₂ hw).2 hk.le
  have h₆ := mul_le_mul_of_nonneg_right (abs_le.mp (h₃ hw)).2 (mul_pos hM hp).le
  have h₇ : A.K i*η = δ*Bstar J.ν k := mul_div_cancel₀ _ hk.ne'
  unfold yieldRate
  rw [sub_mul,div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ (mul_pos hM hp)
  rw [add_mul,sub_mul,div_mul_cancel₀ _ (mul_pos hM hp).ne']
  unfold δ at h₄ h₇
  linarith only [h₄,h₅,h₆,h₇]
end Jet

end Switching.Two
