module
public import MCSSStatementBase

public import FourLine
public import FourTurnFailure

@[expose] public section

/-! Sharper estimates when the first and last y-velocities agree.
Splitting at a single intermediate zero suffices for the fifth powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

theorem zero_cut (hw : Positive (d :: (w ++ [e]))) (he : d.1.2 = e.1.2)
    (hy : Y (d :: (w ++ [e])) 0 = 0) :
    ∃ a b : ℝ, 2*d.2 ≤ a ∧ 2*e.2 ≤ b ∧ a+b=duration (d :: (w++[e])) ∧
      gain (d :: (w ++ [e])) 0 ≤ a^5+b^5 := by
  obtain ⟨hd,hw⟩ := positive_cons.mp hw
  obtain ⟨hw,hew⟩ := positive_append.mp hw
  have he' := (positive_cons.mp hew).1
  let a := 0+sy d*d.2
  let b := Y w a
  have hb : b+sy e*e.2 = 0 := by simpa only [Y,Y_append] using hy
  have hs : a*b ≤ 0 := by
    have h : b = -(sy e*e.2) := by linarith
    rw [h]
    unfold a sy
    rw [he]
    cases e.1.2 <;> norm_num [sgn] <;> nlinarith
  obtain ⟨r,s,p,q,ht,hg,h1,h2⟩ := (Line.of_word hw a).split hs
  have hr : d.2 ≤ r := by simpa [a,abs_mul,abs_of_pos hd] using h1.bound
  have hq : e.2 ≤ s := by
    have hh : |b| ≤ s := by simpa using h2.bound
    rw [show b = -(sy e*e.2) by linarith only [hb],abs_neg,abs_mul,abs_sgn,one_mul,
      abs_of_pos he'] at hh
    exact hh
  have h3 := Line.step e.1.2 b he'.le
  rw [show b+sgn e.1.2*e.2 = 0 from hb] at h3
  have hu := ((Line.step d.1.2 0 hd.le).append h1).upper
  have hv := (h2.append h3).upper
  refine ⟨d.2+r,s+e.2,by linarith only [hr],by linarith only [hq],?_,?_⟩
  · simp only [duration,duration_append]
    linarith only [ht]
  simp only [gain,gain_append]
  change yGain d.1.2 0 d.2 + (gain w a + (yGain e.1.2 b e.2+0)) ≤ _
  linarith only [hu,hv,hg]

theorem fifths (hh : 0 < h) (ha : 2*h ≤ a) (hb : 2*h ≤ b) (ht : a+b=t) :
    h ≤ t/4 ∧ a^5+b^5 ≤ t*(t-2*h)^4 ∧ t*(t-2*h)^4 < t^2*(t-h)^3 := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hr : 0 < t := by linarith
  have hs : 0 < t-2*h := by linarith
  refine ⟨by linarith,?_,?_⟩
  · have hu := pow_le_pow_left₀ hp.le (show a ≤ t-2*h by linarith) 4
    have hv := pow_le_pow_left₀ hq.le (show b ≤ t-2*h by linarith) 4
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hv hq.le,
      congrArg (·*(t-2*h)^4) ht]
  have hx := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (show t-2*h < t-h by linarith) hs.le (by decide : 3 ≠ 0))
    (mul_pos hr hs)
  linarith only [hx,mul_pos (mul_pos hr hh) (pow_pos (by linarith : 0 < t-h) 3)]

theorem same (hw : Positive (d :: (w ++ [e]))) (he : d.1.2 = e.1.2)
    (hx : X (d :: (w ++ [e])) 0 = 0) (hy : Y (d :: (w ++ [e])) 0 = 0) :
    let h := min d.2 e.2
    let t := duration (d :: (w ++ [e]))
    let N := (w.length:ℝ)+1
    0 < h ∧ h ≤ t/4 ∧ gain (d :: (w ++ [e])) 0 ≤ t*(t-2*h)^4 ∧
    (t-h)^3/(N-1/2)^2 ≤ cost (d :: (w ++ [e])) 0 ∧
    gain (d :: (w ++ [e])) 0 < ((N-1/2)*t)^2*cost (d :: (w ++ [e])) 0 := by
  obtain ⟨a,b,ha,hb,ht,hg⟩ := zero_cut hw he hy
  have hd := (positive_cons.mp hw).1
  have hf := (positive_cons.mp (positive_append.mp (positive_cons.mp hw).2).2).1
  have hm : 0 < min d.2 e.2 := lt_min hd hf
  obtain ⟨hh,h₁,h₂⟩ := fifths hm
    (show 2*min d.2 e.2 ≤ a by linarith only [ha,min_le_left d.2 e.2])
    (show 2*min d.2 e.2 ≤ b by linarith only [hb,min_le_right d.2 e.2]) ht
  have hn : 0 < (w.length:ℝ)+1-1/2 := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
  have hp : 0 ≤ duration (d :: (w ++ [e]))-min d.2 e.2 := by linarith only [hm,hh]
  have hc := optimize (U := cost (d :: (w ++ [e])) 0) hn hp
    (fun u hu => by linarith only [omit_shorter hw hx hu])
  refine ⟨hm,hh,hg.trans h₁,hc,?_⟩
  apply ((hg.trans h₁).trans_lt h₂).trans_le
  rw [mul_pow,mul_comm (((w.length:ℝ)+1-1/2)^2),mul_assoc,mul_comm _ (cost _ _)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hc) (sq_nonneg _)

end Groups

end Switching.Four
