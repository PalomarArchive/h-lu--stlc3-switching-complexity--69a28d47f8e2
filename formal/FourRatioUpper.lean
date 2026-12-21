module
public import MCSSStatementBase

public import FourInequality

@[expose] public section

/-! Upper bound for the normalized objective of Appendix A. Dilation
shows that exceeding the bound would give a negative endpoint strictly
before the obstruction time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


theorem before_threshold (hn : 2 ≤ N) (hz : z < 0)
    (h : (0,0,z) ∈ reach T N) : 1/D N < T := by
  by_cases h₂ : N = 2
  · subst N
    simpa [D,show Even 2 by decide,effective_two] using two_negative hz h
  rw [div_lt_iff₀ (D_pos hn),mul_comm,D]
  split
  next he =>
    have hm := he
    obtain ⟨n,h'⟩ := hm
    exact even_negative (by omega) he hz h
  next => exact negative_requires_many hz h

theorem strict_scale (hx : 0 < x) (h : U < x^2*V) :
    ∃ s : ℝ, 0 < s ∧ s < x ∧ U < s^2*V := by
  have hc : Continuous (fun s : ℝ => s^2*V) := by fun_prop
  have h₁ : ∀ᶠ s in 𝓝[<] x, U < s^2*V :=
    (hc.continuousWithinAt (s := Iio x) (x := x)).eventually (lt_mem_nhds h)
  have h₂ : ∀ᶠ s in 𝓝[<] x, 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)
  have h₃ : ∀ᶠ s in 𝓝[<] x, s < x := self_mem_nhdsWithin
  exact (h₂.and (h₃.and h₁)).exists

theorem scaled_return (hx : X w 0 = 0) (hy : Y w 0 = 0) (s : ℝ) :
    run (scale s w) 0 = (0,0,s^3*cost w 0-s^5*gain w 0) := by
  have hs := scaled w s 0 0
  simp only [mul_zero,hx,hy] at hs
  change run _ (0,0,0) = _
  rw [account,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,zero_add]

theorem ratio_bound (hn : 2 ≤ N) (hw : Positive w) (hne : w ≠ [])
    (hl : w.length ≤ N+1) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 := by
  have ht := duration_pos hw hne
  have hd := D_pos hn
  by_contra! h
  have hh : cost w 0 < (1/(D N*duration w))^2*gain w 0 := by
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),mul_comm]
    exact h
  obtain ⟨s,hs,hs',hg⟩ := strict_scale (by positivity) hh
  have hz : s^3*cost w 0-s^5*gain w 0 < 0 := by
    linarith only [mul_lt_mul_of_pos_left hg (pow_pos hs 3)]
  have hp := scale_pos hs hw
  have h₀ : duration (scale s w) < 1/D N := by
    rw [scale_time,lt_div_iff₀ hd]
    linarith only [(lt_div_iff₀ (by positivity)).mp hs']
  apply (lt_irrefl (1/D N))
  apply before_threshold hn hz
  exact ⟨scale s w,by simpa [scale] using hne,hp,by simpa using hl,h₀,
    (chain_iff hp _ _).mpr (scaled_return hx hy s)⟩

theorem ratio_changes (hn : 2 ≤ N) (hw : Positive w) (hne : w ≠ [])
    (hl : Physical.changes w ≤ N) (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ (D N*duration w)^2*cost w 0 := by
  obtain ⟨v,hv,hv',he,ht,hx',hy',hc,hg⟩ := compress hw hne
  rw [ht,hc,hg]
  exact ratio_bound hn hv hv' (he.le.trans (Nat.succ_le_succ hl)) (hx' ▸ hx) (hy' ▸ hy)

end Switching.Four
