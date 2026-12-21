module
public import MCSSStatementBase

public import FourGroupData

@[expose] public section

/-! The two Jensen estimates on the three sets of actual turns,
including a characterization of equality in the final bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

namespace Parts
variable {G : Parts}

theorem Valid.paired (g : G.Valid N) :
    (G.up.sum+G.down.sum)^3/G.R₀^2 = G.up.sum^3/G.A^2+G.down.sum^3/G.B^2 := by
  obtain ⟨ha,hb,_⟩ := g.positive
  rw [g.balanced,capacity_sq ha hb]
  field_simp
  ring

def within (G : Parts) := uniform G.up ∧ uniform G.down ∧ uniform G.mixed
def proportional (G : Parts) := G.R₀*G.mixed.sum = G.M*(G.up.sum+G.down.sum)
def balancedTurns (G : Parts) := G.M = 1 ∧ |G.A-G.B| = 1 ∧ G.proportional ∧ G.within

theorem Valid.first (g : G.Valid N) :
    G.mixed.sum^3/G.M^2+(G.up.sum+G.down.sum)^3/G.R₀^2 ≤ G.price ∧
    (G.mixed.sum^3/G.M^2+(G.up.sum+G.down.sum)^3/G.R₀^2 = G.price ↔ G.within) := by
  obtain ⟨hu,hd,hm⟩ := g.nonempty
  obtain ⟨h₁,e₁⟩ := jensen g.active.1 hu
  obtain ⟨h₂,e₂⟩ := jensen g.active.2.1 hd
  obtain ⟨h₃,e₃⟩ := jensen g.active.2.2 hm
  rw [g.paired,price,within,← e₁,← e₂,← e₃]
  unfold A B M
  refine ⟨by linarith only [h₁,h₂,h₃],?_⟩
  constructor
  · intro h
    exact ⟨by linarith only [h,h₁,h₂,h₃],by linarith only [h,h₁,h₂,h₃],
      by linarith only [h,h₁,h₂,h₃]⟩
  rintro ⟨u,v,w⟩
  linarith only [u,v,w]

theorem Valid.second (g : G.Valid N) :
    G.mass^3/(G.M+G.R₀)^2 ≤ G.mixed.sum^3/G.M^2+(G.up.sum+G.down.sum)^3/G.R₀^2 ∧
    (G.mass^3/(G.M+G.R₀)^2 = G.mixed.sum^3/G.M^2+(G.up.sum+G.down.sum)^3/G.R₀^2 ↔
      G.proportional) := by
  obtain ⟨_,_,hm,hr,_⟩ := g.positive
  obtain ⟨hu,hd,hx⟩ := g.nonempty
  rw [mass,add_comm (G.up.sum+G.down.sum)]
  exact across hm hr (List.sum_pos _ g.active.2.2 hx)
    (add_pos (List.sum_pos _ g.active.1 hu) (List.sum_pos _ g.active.2.1 hd))

theorem Valid.final (g : G.Valid N) :
    G.mass^3/(effective N)^2 ≤ G.price ∧
    (G.mass^3/(effective N)^2 = G.price ↔ G.balancedTurns) := by
  obtain ⟨h₁,e₁⟩ := g.first
  obtain ⟨h₂,e₂⟩ := g.second
  obtain ⟨h₃,e₃⟩ := g.budget
  obtain ⟨_,_,hm,hr,hx⟩ := g.positive
  have h₄ := div_le_div_of_nonneg_left (pow_nonneg hx.le 3) (by positivity)
    (pow_le_pow_left₀ (add_pos hm hr).le h₃ 2)
  refine ⟨h₄.trans (h₂.trans h₁),?_⟩
  constructor
  · intro h
    have he : G.M+G.R₀ = effective N := by
      apply h₃.eq_or_lt.resolve_right
      intro hlt
      have hs := div_lt_div_of_pos_left (pow_pos hx 3) (by positivity)
        (pow_lt_pow_left₀ hlt (add_pos hm hr).le (by decide : 2 ≠ 0))
      exact (hs.trans_le (h₂.trans h₁)).ne h
    obtain ⟨em,ed⟩ := e₃.mp he
    rw [← he] at h
    exact ⟨em,ed,e₂.mp (le_antisymm h₂ (h₁.trans_eq h.symm)),
      e₁.mp (le_antisymm h₁ (h.symm.trans_le h₂))⟩
  rintro ⟨em,ed,ep,ew⟩
  rw [← e₃.mpr ⟨em,ed⟩,e₂.mpr ep,e₁.mpr ew]

end Parts

end Groups

end Switching.Four
