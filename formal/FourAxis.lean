module
public import MCSSStatementBase

public import FourDepth

@[expose] public section

/-! Exact open negative-axis sections, including the unrestricted
union. At N=1 the negative section can be nonempty without interior. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


def axisBound (T : ℝ) (N : ℕ) :=
  if N = 0 then (0:ℝ) else profile (D N*T)*T^5

theorem axisBound_nonneg (hT : 0 < T) (N : ℕ) : 0 ≤ axisBound T N := by
  unfold axisBound
  split
  · exact le_rfl
  exact mul_nonneg (profile_bounds _).1 (pow_nonneg hT.le 5)

theorem clipped_depth (hT : 0 < T) (hn : 1 ≤ N) :
    axisBound T N = max 0 (depth N T) := by
  have hd := D_ge_one hn
  rw [axisBound,ite_eq_right (by omega),profile_formula (mul_pos hd hT),
    max_mul_of_nonneg _ _ (pow_nonneg hT.le 5),zero_mul]
  congr 1
  unfold depth
  field_simp

theorem axis (hT : 0 < T) (hz : z < 0) :
    (0,0,z) ∈ Physical.reach field T N ↔ -z < axisBound T N := by
  rw [negative_iff hT hz]
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · simp [axisBound,hz.le]
  rw [clipped_depth hT hn,lt_max_iff,or_iff_right (not_lt.mpr (neg_pos.mpr hz).le),
    and_iff_right (show 1 ≤ N from hn)]

theorem exact_bound (hT : 0 < T) (N : ℕ) :
    Physical.radius field T N ≤ axisBound T N := by
  apply inradius_upper
  apply radius_upper (axisBound_nonneg hT N)
  exact fun _ hz h => ((axis hT hz).mp h).le

theorem single (hT : 0 < T) :
    ((∃ z : ℝ, z < 0 ∧ (0,0,z) ∈ Physical.reach field T 1) ↔ 1 < T) ∧
      (0:State) ∉ interior (Physical.reach field T 1) := by
  refine ⟨?_,by simp [Physical.four_exact]⟩
  constructor
  · rintro ⟨z,hz,h⟩
    rw [Physical.four_reach] at h
    simpa using negative_requires_many hz h
  intro ht
  have h : 0 < depth 1 T := by
    rw [depth_eq]
    apply mul_pos (pow_pos hT _)
    norm_num [D,abs_of_pos hT]
    exact ht
  refine ⟨-depth 1 T/2,by linarith,(negative_iff hT (by linarith : -depth 1 T/2 < 0)).mpr
    ⟨le_rfl,by linarith⟩⟩


theorem unbounded_axis (hT : 0 < T) (hz : z < 0) :
    (0,0,z) ∈ Physical.all field T ↔ -z < T^5 := by
  simp only [Physical.all,Physical.four_segments,mem_iUnion]
  constructor
  · rintro ⟨N,h⟩
    rw [← Physical.four_reach] at h
    have he := ((negative_iff hT hz).mp h).2
    exact he.trans_le (sub_le_self _ (by positivity))
  intro h
  have hh : 0 < T^5+z := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (T^3/(T^5+z))
  let N := 2*m+1
  have hn : 1 ≤ N := by unfold N; omega
  have he : Odd N := ⟨m,rfl⟩
  have hd : D N = N := by rw [D,ite_eq_right (Nat.not_even_iff_odd.mpr he)]
  refine ⟨N,?_⟩
  rw [← Physical.four_reach,negative_iff hT hz,depth,hd]
  refine ⟨hn,?_⟩
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h₁ : (m:ℝ) ≤ N := by exact_mod_cast (by unfold N; omega : m ≤ N)
  have h₂ : T^3/(T^5+z) < (N:ℝ)^2 := hm.trans_le (h₁.trans (by nlinarith))
  have h₃ := (div_lt_iff₀ hh).mp h₂
  have h₄ : T^3/(N:ℝ)^2 < T^5+z := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end Switching.Four
