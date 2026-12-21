module
public import MCSSStatementBase

public import TwoJump

@[expose] public section

/-! A finite excursion with a quantitatively negative endpoint.
The two arms use the same integer mesh. The joining arc has strictly
positive length, and cancels the second coordinate exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J}

def depth (k : ℕ) : ℝ := Shape.toll k (1/16)

theorem depth_pos (k : ℕ) : 0 < depth k := by unfold depth Shape.toll; positivity

theorem toll_step (R : ℝ) (k : ℕ) : Shape.toll k (R/16) = depth k*R^(2*k+1) := by
  unfold depth Shape.toll
  rw [show R/16 = 1/16*R by ring,mul_pow]
  ring

theorem toll_neg {x : ℝ} (hx : x ≤ 0) (k : ℕ) : Shape.toll k x ≤ 0 := by
  unfold Shape.toll
  rw [pow_succ, mul_comm 2 k, pow_mul]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)
    (by positivity)

def Below (k : ℕ) (c K R : ℝ) (q : State) : Prop :=
  q.1 = 0 ∧ |q.2.1| ≤ R^k ∧ |q.2.2| ≤ K*R^(2*k+1) ∧ q.2.2 ≤ -c*R^(2*k+1)

theorem Room.excursion (U : Room J) (i : Kind) :
    ∃ c K D : ℝ, 0 < c ∧ 0 < K ∧ 0 < D ∧ ∀ᶠ R in 𝓝[>] 0,
    ∃ (n : ℕ) (b : State) (w : Trip F i.allows 0 b),
      0 < n ∧ (n:ℝ)^i.power*R^(timePower k i) ≤ D ∧
      w.time ≤ 12*R ∧ w.len ≤ 4*n+1 ∧ Below k c K R b := by
  have hL := U.Lpos
  have hd := depth_pos k
  let η := min 1 (depth k/(96*U.L))
  have hp : 0 < η := by unfold η; positivity
  have hη : η ≤ 1 := min_le_left _ _
  have hc : 12*U.L*η ≤ depth k/8 := by
    have hh := (le_div_iff₀ (show 0 < 96*U.L by positivity)).mp
      (show η ≤ depth k/(96*U.L) from min_le_right _ _)
    linarith
  let A := armCost U.L k
  let B := jumpCost J.M A k
  have hA : 0 < A := by unfold A armCost; positivity
  have hB : 0 < B := jumpCost_pos J.Mpos hA _
  obtain ⟨D,hD,hmesh⟩ := fine_mesh i J.order hL (show 0 < η/16 by positivity) (by linarith)
  refine ⟨depth k/2,B+A,D,by positivity,by positivity,hD,?_⟩
  have hk := J.order
  filter_upwards [mesh_small U.L hp k,local_small J,small_lt U.pos,
    small_mul (12*U.L) U.pos,
    small_pow 1 (by norm_num : (0:ℝ) < 1/1000000) (by omega : 2 < k),
    small_pow A (by norm_num : (0:ℝ) < 1) (by omega : 2 < 2*k+1),
    small_pow B (show 0 < η/16 by positivity) (by omega : 2*k < 2*k+1),
    small_mul (4*J.M*(tailCost k+B)) (show 0 < depth k/8 by positivity)]
    with R hr hloc hr' hfit h1 h2 h3 h4
  have hR := hr.pos
  have hP := pow_nonneg hR.le (2*k+1)
  have hf : U.Fits 0 (12*R) := by unfold Fits; rw [norm_zero]; linarith
  obtain ⟨n,hn,hn',hfin⟩ := hmesh R hR hr.unit
  obtain ⟨a,u,ha,hu,hu',he,hz,ht⟩ := rise i hr hp hη hn hfin hr'.le
    (a := 0) (y := R/16) (by simpa using hR.le) (by change 0 < _; positivity)
    (by rw [abs_of_pos (by positivity : 0 < R/16)]; linarith)
    (Or.inr le_rfl) rfl (by simp only [Prod.snd_zero, abs_zero]; positivity) (hf.mono (by linarith))
  change |a.2.2-0| ≤ _ at hz
  rw [sub_zero] at hz
  have hfa := hf.next u i.pc (s := 8*R) (by positivity) (by linarith)
  obtain ⟨b,v,hv,hv',hb,hb',he',hz',ht'⟩ :=
    jump i hloc hA (hfa.mono (by linarith)) ha (he.trans (by linarith)) hz (by linarith)
  have hfb := hfa.next v i.pc (s := 4*R) (by positivity) (by linarith)
  obtain ⟨c,w,hc',hw,hw',hy,hz'',ht''⟩ := rise i hr hp hη hn hfin hr'.le
    (abs_le.mpr ⟨hb,hb'.le.trans hR.le⟩) hb' (by simpa using hR.le) (Or.inl le_rfl)
    he' (hz'.trans h3) hfb
  refine ⟨n,c,(u.append v).append w,hn,hn',by simp only [Trip.append_time]; linarith,
    by simp only [Trip.append_len]; omega,hc',hy,?_,?_⟩
  · apply (abs_triangle _ b.2.2).trans
    rw [add_mul,add_comm (B*_)]
    exact add_le_add hz'' hz'
  · have h0 : Shape.toll k 0 = 0 := by simp [Shape.toll]
    rw [ha,toll_step] at ht
    change _ - ((0:ℝ) + Shape.toll k 0) ≤ _ at ht
    rw [h0] at ht
    rw [hc',h0] at ht''
    linarith only [ht,ht',ht'',mul_le_mul_of_nonneg_right hc hP,
      mul_le_mul_of_nonneg_right h4.le hP,toll_neg hb'.le k,mul_nonneg hd.le hP]

end Switching.Two
