module
public import MCSSStatementBase

public import SharpDrive

@[expose] public section

/-! A fast interval leg away from the root of the horizontal forcing
costs at least as much as the target quadratic profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

open Profile

theorem Leg.soft_linear (v : Leg F u a b) {σ B M : ℝ}
    (hs : |σ| = 1) (ha : 0 ≤ B) (hm : 0 ≤ M) (ht : M*v.h ≤ 1/100)
    (he : ∀ t ∈ Ioo 0 v.h, B-M*|(v.g t).2.1| ≤ σ*(act F u (v.g t)).2.1) :
    B^2*v.h^3/24 ≤ v.integral errSq := by
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have hi (t : ℝ) : HasDerivAt (lSquare (σ*B) v.h)
      (linear (σ*B) v.h t ^ 2-2*lWeight (σ*B) v.h t*0) t := by
    simpa only [mul_zero,sub_zero] using dls (σ*B) v.h t
  have hw (t : ℝ) (hx : t ∈ Ioo 0 v.h) :
      2*lWeight (σ*B) v.h t*((act F u (v.g t)).2.1-σ*B-0) ≤
        1/100*(v.g t).2.1^2+B^2*v.h^2/100 := by
    have h₁ : lWeight B v.h t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha
      (by linarith only [width (Ioo_subset_Icc_self hx)] :
        (t-v.h/2)^2/2-v.h^2/8 ≤ 0)
    have h₂ := lWeight_bound B (Ioo_subset_Icc_self hx)
    rw [abs_of_nonpos h₁,abs_of_nonneg ha] at h₂
    rw [sub_zero,show 2*lWeight (σ*B) v.h t*((act F u (v.g t)).2.1-σ*B) =
      2*(-lWeight B v.h t)*(σ^2*B-σ*(act F u (v.g t)).2.1) by unfold lWeight; ring,
      hσ,one_mul]
    have h₃ : B-σ*(act F u (v.g t)).2.1 ≤ M*|(v.g t).2.1| := by linarith only [he t hx]
    apply (mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (neg_nonneg.mpr h₁))).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans
    have hh := v.pos
    have h₄ := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 2*B*v.h*|(v.g t).2.1| by positivity)
    have h₅ := sq_nonneg (B*v.h-|(v.g t).2.1|)
    rw [sub_sq,sq_abs] at h₅
    linarith only [h₄,h₅]
  have h := v.dual (d := fun _ => σ*B) (B := 0) (σ := 1/100) (M := B^2*v.h^2/100)
    (dl (σ*B) v.h) (dlw (σ*B) v.h) hi (by unfold lWeight; ring)
    (by unfold lWeight; ring) hw
  unfold lSquare at h
  simp only [mul_pow,hσ] at h
  have hh := v.pos
  linarith only [h,show 0 ≤ B^2*v.h^3 by positivity]

theorem ShortLeg.far (J : Shape F k) (hδ : 0 < δ) (hη : 0 < η) (B : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b}, ShortLeg J L v →
      δ*L ≤ v.rad → 1/8 ≤ u → ∀ s ∈ Icc 0 v.h, |(v.g s).1| = v.rad →
      η*L ≤ |J.v (v.g s).1-u| → B^2*(wt u)^4*v.rad^2*v.h^5/720 ≤ v.integral errSq := by
  have hm := J.Mpos
  have hk := J.order
  let r := η/(8*(|B|+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : |B| *r ≤ η/8 := by
    unfold r
    field_simp
    linarith
  filter_upwards [small_pos,short_fast J hδ (show 0 < δ/2 by positivity),
    short_fast J hδ (show 0 < η/20 by positivity),short_fast J hδ hr,
    small_mul (2*J.M) (show (0:ℝ) < 1/100 by norm_num),
    small_pow (J.M*J.cap) (show 0 < δ*η/8 by positivity) (by omega : 2 < 2*k+1)]
    with L hL h₀ h₁ h₂ h₃ h₄ u a b v hv hR hu s hs ha hgap
  let σ := orient (v.g s).1 * orient (J.v (v.g s).1-u)
  have hσ : |σ| = 1 := by simp [σ,abs_mul]
  have hR₀ : 0 < v.rad := (mul_pos hδ hL).trans_le hR
  have hh := v.pos
  have hM : J.M*v.h ≤ 1/100 := by
    linarith only [h₃,mul_le_mul_of_nonneg_left hv.duration hm.le]
  have h₅ : |B| *v.h ≤ η/8*L := by
    linarith only [mul_le_mul_of_nonneg_left (h₂ hv hR hu) (abs_nonneg B),
      mul_le_mul_of_nonneg_right hr' hL.le]
  have hcost := v.soft_linear hσ (show 0 ≤ |B| *v.rad*v.h by positivity) hm.le hM
    (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have hq := hv.tube _ ht'
      have hx := (box.mp hq.safe).1
      have hxs := (box.mp (hv.safe _ hs)).1
      have h₆ : v.rad/2 ≤ orient (v.g s).1*(v.g t).1 := by
        linarith only [orient_near (v.g s).1 (v.g t).1,ha,hR,h₀ hv hR hu,hv.diam hs ht']
      have h₇ : η*L/2 ≤ orient (J.v (v.g s).1-u)*(J.v (v.g t).1-u) := by
        have h := orient_near (J.v (v.g s).1-u) (J.v (v.g t).1-u)
        rw [sub_sub_sub_cancel_right] at h
        linarith only [h,hgap,h₁ hv hR hu,hv.diam hs ht',(J.slope _ _ hx hxs).2]
      have h₈ := (J.localB _ hx).2.1
      have h₉ : v.rad/2*1*(η*L/2) ≤
          σ*((v.g t).1*J.B (v.g t).1*(J.v (v.g t).1-u)) := by
        apply (mul_le_mul (mul_le_mul h₆ h₈ zero_le_one (by linarith only [h₆,hR₀]))
          h₇ (by positivity) (mul_nonneg (by linarith only [h₆,hR₀])
            (by linarith only [h₈]))).trans
        exact le_of_eq (by unfold σ; ring)
      have hw := orient_error hσ (J.horiz _ hv.pc _ hq.safe)
      have h₁₀ := mul_le_mul_of_nonneg_left hq.w hm.le
      linarith only [h₉,hw,h₁₀,h₄,mul_le_mul_of_nonneg_right hR (mul_pos hη hL).le,
        mul_le_mul_of_nonneg_left h₅ hR₀.le])
  rw [mul_pow,mul_pow,sq_abs] at hcost
  have hp := pow_le_one₀ (wt_mem hv.pc).1 (wt_mem hv.pc).2 (n := 4)
  apply le_trans _ hcost
  linarith only [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ B^2*v.rad^2*v.h^5 by positivity),show 0 ≤ B^2*v.rad^2*v.h^5 by positivity]

end Switching.Two
