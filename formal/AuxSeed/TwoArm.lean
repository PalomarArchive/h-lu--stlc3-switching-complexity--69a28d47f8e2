module

public import AuxSeed.TwoHeight
public import AuxSeed.TwoScale

@[expose] public section

/-! Closing the small-error estimates on one rising arm. Constants are kept
explicit when choosing the mesh, and independent of its number of cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J}

theorem Trip.two_max (w : Trip F C a b) (h1 : w.On (fun q => ‖q‖ ≤ 1)) :
    ∃ E W : ℝ, 0 ≤ E ∧ E ≤ 1 ∧ 0 ≤ W ∧ W ≤ 1 ∧ w.On (Tube E W) ∧
      (∀ A : ℝ, w.On (fun q => |q.2.1| ≤ A) → E ≤ A) ∧
      (∀ A : ℝ, w.On (fun q => |q.2.2| ≤ A) → W ≤ A) := by
  obtain ⟨E,he,he'⟩ := w.max (show Continuous (fun q : State => |q.2.1|) by fun_prop)
  obtain ⟨W,hw,hw'⟩ := w.max (show Continuous (fun q : State => |q.2.2|) by fun_prop)
  exact ⟨E,W,(abs_nonneg _).trans he.left,he' _ (h1.imp fun _ h => (box.mp h).2.1),
    (abs_nonneg _).trans hw.left,hw' _ (h1.imp fun _ h => (box.mp h).2.2),he.and hw,he',hw'⟩

theorem abs_triangle (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_sub_le x y 0

theorem close_tube {E W B H : ℝ} (he : 0 ≤ E) (hw : 0 ≤ W) (hw1 : W ≤ 1)
    (hb' : B^2 ≤ H/256)
    (hy : E ≤ (E+W)/16 + B) (hz : W ≤ (2*E^2+W)/16 + H/8) : E^2+W ≤ H := by
  have h := pow_le_pow_left₀ he hy 2
  linarith only [h,hb',hz,sq_nonneg (E-W),sq_nonneg ((E+W)/16-B),
    mul_le_of_le_one_right hw hw1,sq_nonneg E,hw]

def armCost (L : ℝ) (k : ℕ) := 100*L*5^(2*k)

structure MeshScale (L η R : ℝ) (k : ℕ) : Prop where
  pos : 0 < R
  unit : R ≤ 1
  fine : 4*L*R ≤ 1/16
  low : 8*L*5^(2*k)*R ≤ η/16
  high : 5^(2*k+1)*R ≤ η

theorem mesh_small (L : ℝ) {η : ℝ} (hp : 0 < η) (k : ℕ) :
    ∀ᶠ R in 𝓝[>] 0, MeshScale L η R k := by
  filter_upwards [small_pos,small_lt (by norm_num : (0:ℝ) < 1),
    small_mul (4*L) (by norm_num : (0:ℝ) < 1/16),
    small_mul (8*L*5^(2*k)) (show 0 < η/16 by positivity),
    small_mul (5^(2*k+1)) hp] with R h1 h2 h3 h4 h5
  exact ⟨h1,h2.le,h3.le,h4.le,h5.le⟩

theorem Room.track_bounds {R η A B : ℝ} (i : Kind)
    (hr : MeshScale U.L η R k) (hp : 0 < η) (hη : η ≤ 1)
    (w : Trip F i.allows a b) (hx : |a.1| ≤ R) (hy : a.2.1 = 0)
    (hz : |a.2.2| ≤ η/16*R^(2*k)) (hf : U.Fits a (4*R)) (ht : w.time ≤ 4*R)
    (hw : Tracks w U.L A B) (ha : 0 ≤ A) (hb : A*(4*R)+B ≤ η/16*R^k) :
    |b.2.1| ≤ R^k ∧ |b.2.2-a.2.2| ≤ armCost U.L k * R^(2*k+1) ∧
    b.2.2+Shape.toll k b.1-(a.2.2+Shape.toll k a.1) ≤ 12*U.L*η*R^(2*k+1) := by
  have hR := hr.pos
  have hL := U.Lpos
  have hm := J.Mpos
  have h0 := w.nonneg
  have hd := hf.stays w i.pc ht
  have hs := hd.imp (fun _ h => h.trans U.data)
  have h1 := hd.imp (fun _ h => h.trans U.one)
  have h2 : w.On (fun q => |q.1| ≤ 5*R) :=
    (J.radius w i.pc hs).imp (fun _ h => by linarith)
  obtain ⟨E,W,he,he',hw0,hw1,htube,hemax,hwmax⟩ := w.two_max h1
  have h3 := (hw E W htube).2
  have h4 := J.z_swing w i.pc hs h1 h2 htube
  have hE : E ≤ (E+W)/16+η/16*R^k := by
    have hs' : U.L*w.time ≤ 1/16 := by linarith [mul_le_mul_of_nonneg_left ht hL.le,hr.fine]
    apply hemax
    exact h3.imp fun q h => by
      rw [hy,sub_zero] at h
      linarith only [h,hb,mul_le_mul_of_nonneg_left ht ha,
        mul_le_mul_of_nonneg_right hs' (add_nonneg he hw0)]
  have hM : J.M*w.time ≤ U.L*(4*R) := mul_le_mul U.big ht h0 hL.le
  have hW : W ≤ (2*E^2+W)/16 + (η*R^(2*k))/8 := by
    have h5 : J.M*w.time ≤ 1/16 := by linarith only [hM,hr.fine]
    have h6 : J.M*w.time*(2*5^(2*k)) ≤ η/16 := by
      linarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ (2:ℝ)*5^(2*k) by positivity),hr.low]
    apply hwmax
    exact h4.imp fun q h => by
      rw [mul_pow] at h
      apply (abs_triangle _ a.2.2).trans
      linarith only [h,hz,mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2*E^2+W by positivity),
        mul_le_mul_of_nonneg_right h6 (pow_nonneg hR.le (2*k))]
  have hsq : (η/16*R^k)^2 ≤ (η*R^(2*k))/256 := by
    rw [mul_pow,mul_comm 2 k,pow_mul]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hη) (sq_nonneg (R^k))]
  have H := close_tube he hw0 hw1 hsq hE hW
  have H' := H.trans (mul_le_of_le_one_left (pow_nonneg hR.le (2*k)) hη)
  have h5 : 1 ≤ (5:ℝ)^(2*k) := one_le_pow₀ (by norm_num)
  refine ⟨htube.right.1.trans ?_,h4.right.trans ?_,(J.rising w i.pc hs h1 h2 htube).trans ?_⟩
  · apply (pow_le_pow_iff_left₀ he (pow_nonneg hR.le k) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm k 2]
    linarith only [H',hw0]
  · rw [mul_right_comm J.M _ w.time, mul_pow (5:ℝ) R,armCost,pow_succ R]
    have h6 : 2*E^2+2*(5^(2*k)*R^(2*k))+W ≤ 4*5^(2*k)*R^(2*k) := by
      linarith only [H',hw0,mul_le_mul_of_nonneg_right h5 (pow_nonneg hR.le (2*k))]
    apply (mul_le_mul hM h6 (by positivity) (by positivity)).trans
    linarith only [show 0 ≤ U.L*5^(2*k)*R^(2*k)*R by positivity]
  · rw [mul_right_comm J.M _ w.time, mul_pow (5:ℝ) R,pow_succ R]
    have h6 : 2*E^2+5^(2*k+1)*(R^(2*k)*R)+W ≤ 3*η*R^(2*k) := by
      linarith only [H,hw0,mul_le_mul_of_nonneg_right hr.high (pow_nonneg hR.le (2*k))]
    exact (mul_le_mul hM h6 (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)

theorem Room.rise {R η y : ℝ} (i : Kind)
    (hr : MeshScale U.L η R k) (hp : 0 < η) (hη : η ≤ 1)
    {n : ℕ} (hn : 0 < n) (hmesh : Fine i U.L R (η/16) k n)
    (hR : R ≤ U.d) (hx : |a.1| ≤ R) (hxy : a.1 < y) (hy : |y| ≤ R)
    (hside : y ≤ 0 ∨ 0 ≤ a.1) (he : a.2.1 = 0) (hz : |a.2.2| ≤ η/16*R^(2*k))
    (hf : U.Fits a (4*R)) :
    ∃ (b : State) (w : Trip F i.allows a b), b.1 = y ∧ w.time ≤ 4*R ∧ w.len ≤ 2*n ∧
      |b.2.1| ≤ R^k ∧ |b.2.2-a.2.2| ≤ armCost U.L k * R^(2*k+1) ∧
      b.2.2+Shape.toll k b.1-(a.2.2+Shape.toll k a.1) ≤ 12*U.L*η*R^(2*k+1) := by
  have hh : y-a.1 ≤ R := by
    rcases hside with h|h
    · linarith [(abs_le.mp hx).1]
    · linarith [(abs_le.mp hy).2]
  have h4 := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)
  obtain ⟨b,w,hb,ht,hl,hs⟩ := i.arm hn hxy hside hx hy hR rfl (hf.mono h4)
  have hd : 0 ≤ (y-a.1)/n := div_nonneg (sub_nonneg.mpr hxy.le) (by positivity)
  refine ⟨b,w,hb,ht.trans h4,hl,track_bounds i hr hp hη w hx he hz hf (ht.trans h4) hs
    (i.bias_pos U.Lpos.le hd) (hmesh _ hd ?_)⟩
  gcongr

end ProofSeedSwitching.Two
