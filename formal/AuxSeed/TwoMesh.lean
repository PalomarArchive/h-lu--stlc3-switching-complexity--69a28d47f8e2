module

public import AuxSeed.TwoEndpoint
public import AuxSeed.TwoInterval

@[expose] public section

/-! Equal-width rising cells in either half-line. Control amplitudes are
selected separately on each interval, and the number of actual legs is bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J}

namespace Kind
def bias : Kind → ℝ → ℝ → ℝ
  | ends,L,d => 4*L*d
  | interval,_,_ => 0

def swing : Kind → ℝ → ℝ → ℝ
  | ends,R,d => 24*R*d
  | interval,R,d => 120*R*d^2

theorem bias_pos (i : Kind) {L d : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ d) : 0 ≤ i.bias L d := by
  cases i <;> simp only [bias] <;> positivity

theorem swing_pos (i : Kind) {R d : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ d) : 0 ≤ i.swing R d := by
  cases i <;> simp only [swing] <;> positivity

theorem cell (i : Kind) {x y R : ℝ} (h : x < y) (he : y ≤ 0 ∨ 0 ≤ x)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ U.d) (ha : a.1 = x)
    (hf : U.Fits a (4*(y-x))) :
    ∃ (b : State) (w : Trip F i.allows a b), b.1 = y ∧ w.time ≤ 4*(y-x) ∧ w.len ≤ 2 ∧
      Tracks w U.L (i.bias U.L (y-x)) (i.swing R (y-x)) := by
  cases i
  · exact Room.end_cell h hx hR ha hf
  · exact Room.interval_cell h he hx hy hR ha hf

theorem mesh (i : Kind) (n : ℕ) {x y R d : ℝ}
    (he : y ≤ 0 ∨ 0 ≤ x) (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ U.d)
    (hd : 0 < d) (hn : y-x = n*d) (ha : a.1 = x)
    (hf : U.Fits a (4*(y-x))) :
    ∃ (b : State) (w : Trip F i.allows a b), b.1 = y ∧ w.time ≤ 4*(y-x) ∧ w.len ≤ 2*n ∧
      Tracks w U.L (i.bias U.L d) (i.swing R d) := by
  have hr := (abs_nonneg _).trans hx
  induction n generalizing a x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    exact ⟨a,.nil _,by linarith,by simp [Trip.time,hn],by simp [Trip.len],
      Tracks.nil _ (i.swing_pos hr hd.le)⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hny : y-(x+d) = n*d := by linarith
    have hxy : x+d ≤ y := by linarith [show 0 ≤ (n:ℝ)*d by positivity]
    have hxd : x < x+d := by linarith
    have hx' : |x+d| ≤ R := abs_le.mpr ⟨(abs_le.mp hx).1.trans hxd.le,hxy.trans (abs_le.mp hy).2⟩
    have hs := he.imp_left hxy.trans
    have hf' := hf.mono (show 4*(x+d-x) ≤ 4*(y-x) by linarith)
    obtain ⟨b,w,hb,hw,hl,ht⟩ := i.cell hxd hs hx hx' hR ha hf'
    rw [add_sub_cancel_left] at ht
    have hr' := he.imp_right (fun h => h.trans hxd.le)
    have hfb := hf.next w i.pc (show 0 ≤ 4*(y-(x+d)) by linarith) (by linarith)
    obtain ⟨c,v,hc,hv,hl',ht'⟩ := ih hr' hx' hny hb hfb
    exact ⟨c,w.append v,hc,by rw [Trip.append_time]; linarith,
      by rw [Trip.append_len]; omega,ht.append ht' U.Lpos.le (i.bias_pos U.Lpos.le hd.le)⟩

theorem arm (i : Kind) {n : ℕ} (hn : 0 < n) {x y R : ℝ} (hxy : x < y)
    (he : y ≤ 0 ∨ 0 ≤ x) (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ U.d) (ha : a.1 = x)
    (hf : U.Fits a (4*(y-x))) :
    ∃ (b : State) (w : Trip F i.allows a b), b.1 = y ∧ w.time ≤ 4*(y-x) ∧ w.len ≤ 2*n ∧
      Tracks w U.L (i.bias U.L ((y-x)/n)) (i.swing R ((y-x)/n)) :=
  i.mesh n he hx hy hR (div_pos (sub_pos.mpr hxy) (by positivity))
    (mul_div_cancel₀ _ (by positivity)).symm ha hf

end Kind


end ProofSeedSwitching.Two
