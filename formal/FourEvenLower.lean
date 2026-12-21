module
public import MCSSStatementBase

public import FourLine
public import FourRates

@[expose] public section

/-! Necessity of the even threshold, for arbitrary positive lengths.
The supporting-line parameter τ times the retained length gives a direct
contradiction under the strict time budget, without taking a maximizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

theorem support_test {a : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hU : ∀ u : ℝ, 0 ≤ u → 3*u^2*x ≤ U+2*a*u^3)
    (hV : V ≤ t^2*x^3) (he : U < V) : 1 < a*t := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg t) (pow_nonneg hx 3))
  linarith only [hh,hU (t*x) (mul_nonneg ht hx),hV,he]

theorem equal_dirs (hn : 4 ≤ N) (hlen : (w++[e]).length = N)
    (hw : Positive (d :: (w ++ [e]))) (hx : X (d :: (w ++ [e])) 0 = 0)
    (hy : Y (d :: (w ++ [e])) 0 = 0) (he : d.1.2 = e.1.2)
    (hz : cost (d :: (w ++ [e])) 0 < gain (d :: (w ++ [e])) 0) :
    1 < effective N * duration (d :: (w ++ [e])) := by
  have h := effective_ge (show 4 ≤ (N:ℝ) by exact_mod_cast hn)
  rw [List.length_append,List.length_singleton] at hlen
  have hl : (w.length:ℝ)+1 = N := by exact_mod_cast hlen
  have hh : min d.2 e.2 ≤ duration (d :: (w ++ [e])) := by
    rw [duration]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (duration_nonneg (positive_cons.mp hw).2))
  apply support_test (duration_nonneg hw) (sub_nonneg.mpr hh) _ (gain_same hw he hy) hz
  intro u hu
  apply (omit_shorter hw hx hu).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hl,h]) (pow_nonneg hu 3))

theorem even_word (hn : 4 ≤ N) (hev : Even N) (hlen : w.length = N)
    (hw : Positive (d::w)) (hx : X (d::w) 0 = 0) (hy : Y (d::w) 0 = 0)
    (hz : cost (d::w) 0 < gain (d::w) 0) :
    1 < effective N * duration (d::w) := by
  by_cases hdir : d.1.2 = (last d w).1.2
  · have hne : w ≠ [] := by intro h; simp [h] at hlen; omega
    obtain ⟨v,e,rfl⟩ : ∃ v e, w = v++[e] := ⟨_,_,(List.dropLast_append_getLast hne).symm⟩
    rw [last_append] at hdir
    exact equal_dirs hn hlen hw hx hy hdir hz
  have hV := gain_le hw hy
  rw [show (5:ℕ)=2+3 by decide,pow_add] at hV
  apply support_test (duration_nonneg hw) (duration_nonneg hw) _ hV hz
  intro u hu
  by_cases hh : High d w 0
  · obtain ⟨r,s,ξ,hr,hs,h1,h2,hb⟩ := high_bill hn hev hlen hdir
    apply (dual_return hr hs h1 h2 hu hh hx hy).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hb]) (pow_nonneg hu 3))
  have h := effective_ge (show 4 ≤ (N:ℝ) by exact_mod_cast hn)
  have ht := failed_turn hw hx hh hu
  rw [hlen] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [h]) (pow_nonneg hu 3)))

theorem even_negative (hn : 4 ≤ N) (hev : Even N) (hz : z < 0)
    (hr : (0,0,z) ∈ reach T N) : 1 < effective N * T := by
  have hp := effective_pos (show 4 ≤ (N:ℝ) by exact_mod_cast hn)
  obtain ⟨w,hne,hw,hlen,ht,hc⟩ := hr
  have hT := (duration_pos hw hne).trans ht
  by_cases hl : w.length ≤ N
  · have hh := negative_requires_many (T := T) (N := N-1) hz
      ⟨w,hne,hw,by omega,ht,hc⟩
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
    exact hh.trans_le (mul_le_mul_of_nonneg_right
      (by linarith [effective_ge (show 4 ≤ (N:ℝ) by exact_mod_cast hn)]) hT.le)
  cases w with
  | nil => contradiction
  | cons d w =>
    obtain ⟨hx,hy,he⟩ := endpoint ((chain_iff hw _ _).mp hc)
    exact (even_word hn hev (by rw [List.length_cons] at hlen hl; omega)
      hw hx hy (sub_neg.mp (he.trans_lt hz))).trans (mul_lt_mul_of_pos_left ht hp)

end Switching.Four
