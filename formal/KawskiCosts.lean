module
public import MCSSStatementBase

public import KawskiCell

@[expose] public section

/-! Mesh choice for the specified final time and amplitude.
The time spent in motion is fixed before the two holding times are chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

theorem mesh_choice (ha : 0 < A) (ht : 0 < T) :
    ∃ (n : ℕ) (d b : ℝ), 0 < n ∧ 0 < d ∧ 0 < b ∧ 2*|b| ≤ A*d ∧
      72*n*d*rate b d n < (T-72*n*d)*(level b d n)^7 := by
  let D := T/1000000
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(A*D^6))
  have hnp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hnp
  let d := D/n
  let b := A*d/2
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : n*d = D := by unfold d; field_simp
  refine ⟨n,d,b,hn',hd,hb,by rw [abs_of_pos hb]; unfold b; linarith,?_⟩
  have hp : 1 ≤ 2*(n:ℝ)^7*b*d^5 := by
    calc
      1 ≤ n*(A*D^6) := ((div_lt_iff₀ (by positivity)).mp hn).le
      _ = _ := by rw [← he]; unfold b; ring
  have hq : (peak b d)^2 ≤ (level b d n)^7 := by
    rw [peak,abs_of_pos hb,level]
    calc
      (4*b^3*d)^2 ≤ (4*b^3*d)^2*(2*(n:ℝ)^7*b*d^5) := le_mul_of_one_le_right (sq_nonneg _) hp
      _ = 32*(n:ℝ)^7*b^7*d^7 := by ring
      _ ≤ (6:ℝ)^7*(n:ℝ)^7*b^7*d^7 := by gcongr; norm_num
      _ = _ := by ring
  have hu : rate b d n ≤ 2188*(level b d n)^7 := by
    rw [rate,abs_of_pos hb]
    linarith only [hq]
  have hh : 0 < level b d n := by unfold level; positivity
  calc
    _ ≤ 72*n*d*(2188*(level b d n)^7) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (72*n*d*2188)*(level b d n)^7 := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      unfold D at he
      linarith only [he,ht]

theorem both_sides {n : ℕ} (ha : 0 < A) (hd : 0 < d) (hb : 2*|b| ≤ A*d) :
    ∃ c, |c| ≤ 72*n*d*rate b d n ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      Move A (72*n*d+α+β) 0 0 0 0 0 0 (c+(β-α)*(level b d n)^7) := by
  obtain ⟨v,w,hv,hw,hv',hw'⟩ := climb ha hd hb (le_refl n)
  obtain ⟨u,r,hu,hr,hu',hr'⟩ := climb (b := -b) ha hd (by rwa [abs_neg]) (le_refl n)
  rw [show rate (-b) d n = rate b d n by simp [rate,peak]] at hu' hr'
  refine ⟨(v+w)+(u+r),?_,?_⟩
  · apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
    linarith only [hv',hw',hu',hr']
  intro α β hα hβ
  have hm := ((hv.join (hold ha hα _)).join hw).join ((hu.join (hold ha hβ _)).join hr)
  rw [show level (-b) d n = -level b d n by unfold level; ring] at hm
  convert hm using 1 <;> ring

end Switching.Access.Kawski
