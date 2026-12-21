module
public import MCSSStatementBase

public import FourGroupJensen

@[expose] public section

/-! The necessary amplitudes at every even-budget maximizer.
The order of the two same-sign populations need not be prescribed. -/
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

def template (G : Parts) (N : ℕ) (t : ℝ) :=
  G.mixed = [t/(2*effective N)] ∧ |G.A-G.B| = 1 ∧
  G.up.sum = t*P (N-1)/(4*effective N) ∧
  G.down.sum = t*P (N-1)/(4*effective N) ∧
  G.up = List.replicate G.up.length (t*P (N-1)/(4*effective N)/G.A) ∧
  G.down = List.replicate G.down.length (t*P (N-1)/(4*effective N)/G.B)

theorem fixed {l : List ℝ} (hl : uniform l) :
    l = List.replicate l.length (l.sum/l.length) :=
  (List.eq_replicate_iff.mpr ⟨rfl,hl⟩)

theorem Valid.template_of_eq (g : G.Valid N) (he : G.balancedTurns)
    (ht : t = 2*G.mass) : G.template N t := by
  obtain ⟨hm,hd,hp,h₁,h₂,h₃⟩ := he
  obtain ⟨_,_,_,hr,_⟩ := g.positive
  have hef := g.budget.2.mpr ⟨hm,hd⟩
  have h₀ : 0 < effective N := by linarith only [hm,hr,hef]
  have hs : P (N-1) = G.R₀ := by
    have h : effective N = 1+P (N-1) := rfl
    linarith only [hm,hef,h]
  have hc := g.balanced
  unfold proportional at hp
  unfold mass at ht
  rw [hm] at hp
  have hu : G.mixed.sum = t/(2*effective N) := by
    rw [eq_div_iff (by positivity),← hef,hm]
    linarith only [hp,ht]
  have hv : G.up.sum = t*P (N-1)/(4*effective N) := by
    rw [hs,eq_div_iff (by positivity),← hef,hm]
    linarith only [hp,congrArg (·*G.R₀) ht,hc,congrArg (·*G.R₀) hc]
  have hw := hc.symm.trans hv
  have hn : G.mixed.length = 1 := by exact_mod_cast hm
  refine ⟨?_,hd,hv,hw,?_,?_⟩
  · have h := fixed h₃
    rw [hn,hu,Nat.cast_one,div_one,List.replicate_one] at h
    exact h
  · simpa only [hv,A] using fixed h₁
  simpa only [hw,B] using fixed h₂

end Parts

theorem grouped (he : Even w.length) (hs : d.1.2 ≠ (last d w).1.2)
    (h : High d w 0) (hx : X (d::w) 0 = 0) (hy : Y (d::w) 0 = 0) :
    let G := tally d w 0
    let t := duration (d::w)
    let n := w.length
    t^3/(effective n)^2 ≤ cost (d::w) 0 ∧
    (t^3/(effective n)^2 = cost (d::w) 0 ↔ G.balancedTurns) ∧
    (t^3/(effective n)^2 = cost (d::w) 0 → G.template n t) := by
  have g := Parts.valid he hs h hx hy
  obtain ⟨h₁,h₂⟩ := g.final
  obtain ⟨_,ht,hc,_⟩ := tally_sums h hx
  simp only [L,mul_zero,neg_zero,zero_add,zero_pow (by decide : 3 ≠ 0)] at ht hc
  dsimp only
  rw [ht,hc,← h₂,mul_pow,mul_div_assoc]
  refine ⟨?_,?_,?_⟩
  · linarith only [h₁]
  · constructor <;> intro h₃ <;> linarith only [h₃]
  intro h₃
  exact g.template_of_eq (h₂.mp (by linarith only [h₃])) rfl

end Groups

end Switching.Four
