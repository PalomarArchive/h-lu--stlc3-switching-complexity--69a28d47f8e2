module
public import MCSSStatementBase

public import FourCorrect

@[expose] public section

/-! The clipped profile is continuous even at zero budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

def profile (x : ℝ) := 1-((max 1 x)⁻¹)^2
def radius (T : ℝ) (N : ℕ) := inradius (reach T N)
def unrestricted (T : ℝ) := ⋃ N : ℕ, reach T N
def fullRadius (T : ℝ) := inradius (unrestricted T)

theorem profile_bounds (x : ℝ) : profile x ∈ Icc (0:ℝ) 1 := by
  have h : 1 ≤ max 1 x := le_max_left _ _
  have hp : 0 < max 1 x := zero_lt_one.trans_le h
  have h1 : (max 1 x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  unfold profile
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by positivity) h1),sub_le_self _ (sq_nonneg _)⟩

theorem profile_zero (hx : x ≤ 1) : profile x = 0 := by simp [profile,max_eq_left hx]

theorem profile_active (hx : 1 ≤ x) : profile x = 1-(x⁻¹)^2 := by
  rw [profile,max_eq_right hx]

theorem profile_mono : Monotone profile := by
  intro x y h
  have hp : 0 < max 1 x := lt_max_of_lt_left zero_lt_one
  have hp' : 0 < max 1 y := lt_max_of_lt_left zero_lt_one
  exact sub_le_sub le_rfl (pow_le_pow_left₀ (inv_pos.mpr hp').le
    ((inv_le_inv₀ hp' hp).mpr (max_le_max le_rfl h)) 2)

theorem profile_continuous : Continuous profile := by
  have h : ∀ x : ℝ, max 1 x ≠ 0 := fun _ => (lt_max_of_lt_left zero_lt_one).ne'
  unfold profile
  fun_prop

theorem profile_shift {d : ℝ} (hd : 0 ≤ d) (h : x ≤ y+d) :
    profile x ≤ profile y + 2*d := by
  rcases le_total x y with he|he
  · linarith only [profile_mono he,hd]
  let a := max 1 x
  let b := max 1 y
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have h1 : b ≤ a := max_le_max le_rfl he
  have h2 : a ≤ b+d := max_le (by linarith) (h.trans (add_le_add (le_max_right _ _) le_rfl))
  have hp := zero_lt_one.trans_le ha
  have hp' := zero_lt_one.trans_le hb
  have h3 : b⁻¹-a⁻¹ ≤ d := by
    rw [show b⁻¹-a⁻¹ = (a-b)/(a*b) by field_simp,div_le_iff₀ (by positivity)]
    have hm : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
    exact (show a-b ≤ d by linarith).trans (le_mul_of_one_le_right hd hm)
  have h4 : 0 ≤ b⁻¹-a⁻¹ := sub_nonneg.mpr ((inv_le_inv₀ hp hp').mpr h1)
  have h5 : a⁻¹+b⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ ha,inv_le_one_of_one_le₀ hb]
  change 1-(a⁻¹)^2 ≤ 1-(b⁻¹)^2+2*d
  linarith only [mul_le_mul h5 h3 h4 (by norm_num : (0:ℝ) ≤ 2)]

theorem depth_bound (hT : 0 < T) (hz : z < 0) (hr : (0,0,z) ∈ reach T N) :
    -z ≤ profile (N*T)*T^5 := by
  have hn := negative_requires_many hz hr
  have hp : 0 < (N:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ) < N*T) hT.le
  obtain ⟨w,hne,hw,hl,ht,hc⟩ := hr
  let a := duration w
  have ha : 0 < a := duration_pos hw hne
  have hh := word_bound (div_pos ha hp).le hw hne hl ((chain_iff hw _ _).mp hc)
  have he : -z ≤ (1-(((N:ℝ)*a)⁻¹)^2)*a^5 := by
    have hc' : (1-(((N:ℝ)*a)⁻¹)^2)*a^5 =
        a^5-(3*(a/N)^2*a - 2*N*(a/N)^3) := by field_simp; ring
    rw [hc']
    unfold a at *
    linarith only [hh]
  refine he.trans (mul_le_mul ?_ (pow_le_pow_left₀ ha.le ht.le 5)
    (pow_nonneg ha.le 5) (profile_bounds _).1)
  rw [profile_active hn.le]
  exact sub_le_sub le_rfl (pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr (mul_le_mul_of_nonneg_left ht.le hp.le)) _)

theorem radius_finite (hT : 0 < T) (N : ℕ) : BddAbove (radii (reach T N)) :=
  ⟨_,radius_upper (mul_nonneg (profile_bounds _).1 (pow_nonneg hT.le _))
    (fun _ => depth_bound hT)⟩

theorem normalized (hT : 0 < T) (N : ℕ) :
    radius T N / T^5 ∈ Icc (0:ℝ) (profile (N*T)) := by
  refine ⟨div_nonneg (inradius_nonneg (radius_finite hT N)) (pow_nonneg hT.le _),?_⟩
  exact (div_le_iff₀ (pow_pos hT 5)).mpr (inradius_upper
    (radius_upper (mul_nonneg (profile_bounds _).1 (pow_nonneg hT.le _)) (fun _ => depth_bound hT)))

theorem unrestricted_upper (hT : 0 < T) :
    T^5 ∈ upperBounds (radii (unrestricted T)) := by
  apply radius_upper (by positivity)
  intro z hz hr
  obtain ⟨N,hn⟩ := mem_iUnion.mp hr
  exact (depth_bound hT hz hn).trans (mul_le_of_le_one_left
    (pow_nonneg hT.le _) (profile_bounds _).2)

end Switching.Four
