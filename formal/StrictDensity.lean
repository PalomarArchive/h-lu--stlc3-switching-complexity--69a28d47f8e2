module
public import MCSSStatementBase

public import DensityOptimal

@[expose] public section

/-! Strict cost gap for each fixed density that stays positive at
the endpoints. The lower supporting line is already strict at t=0. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {i : Kind} {f : ℝ → ℝ} {ν δ e b : ℝ}

theorem Density.strict_cost (hf : Density f) (i : Kind) (hν : 0 < ν) :
    (Astar ν i)^i.j < expense ν i f := by
  let a := Astar ν i
  have ha : 0 < a := Astar_pos hν i
  have hc : Continuous (fun t => (tent ν t)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (cont_tent _)
  have h₁ := (hc.intervalIntegrable (μ := volume) 0 1).const_mul ((i.j:ℝ)*a^i.power)
  have h₂ := (hf.cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul
    ((i.power:ℝ)*a^i.j)
  have h₃ : (i.power:ℝ) > 0 := by cases i <;> norm_num [Kind.power]
  have hp := hf.pos 0 (left_mem_Icc.mpr zero_le_one)
  have h : (∫ t in (0:ℝ)..1, (i.j:ℝ)*a^i.power*(tent ν t)^i.α -
      (i.power:ℝ)*a^i.j*f t) < expense ν i f := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    · exact (continuousOn_const.mul hc.continuousOn).sub (continuousOn_const.mul hf.cont)
    · exact ((cont_tent ν).pow 2).continuousOn.div (hf.cont.pow i.power)
        fun t ht => (pow_pos (hf.pos t ht) _).ne'
    · exact fun t ht => i.density_point (tent_nonneg hν.le (Ioc_subset_Icc_self ht))
        (hf.pos t (Ioc_subset_Icc_self ht)) ha.le
    refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    have h₀ : tent ν 0 = 0 := by simp [tent]
    rw [h₀,Real.zero_rpow i.αpos.ne',mul_zero,zero_sub,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact neg_lt_zero.mpr (by positivity)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hf.mass,i.tent_low hν] at h
  have hh : (i.j:ℝ)*a^i.power*Astar ν i-(i.power:ℝ)*a^i.j*1 = (Astar ν i)^i.j := by
    simp only [a,Kind.j,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  rwa [hh] at h

namespace Smoothing

def mesh (i : Kind) (e t : ℝ) := (2*min t (1-t)+e)^i.α

def density (i : Kind) (e t : ℝ) :=
  mesh i e t / ∫ x in (0:ℝ)..1, mesh i e x

theorem equals_normalized (i : Kind) (hν : 0 < ν) (he : 0 < e) :
    EqOn (density i e) (i.normalized ν (ν/2*e)) (Icc 0 1) := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      i.shifted ν (ν/2*e) t = (ν/2)^i.α * mesh i e t := by
    rw [Kind.shifted,tent,show ν*min t (1-t)+ν/2*e = ν/2*(2*min t (1-t)+e) by ring,
      Real.mul_rpow (half_pos hν).le (by
        have hh : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
        positivity)]
    rfl
  have hu : i.total ν (ν/2*e) = (ν/2)^i.α * ∫ x in (0:ℝ)..1, mesh i e x := by
    rw [Kind.total,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le zero_le_one]
  intro t ht
  rw [density,Kind.normalized,hu,h t ht]
  exact (mul_div_mul_left _ _ (Real.rpow_pos_of_pos (half_pos hν) i.α).ne').symm

theorem density_two (i : Kind) (e : ℝ) : density i e = i.normalized 2 e := rfl

theorem expense_eq (i : Kind) (hν : 0 < ν) (he : 0 < e) :
    expense ν i (density i e) = expense ν i (i.normalized ν (ν/2*e)) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [equals_normalized i hν he ht]

theorem cost (i : Kind) (hν : 0 < ν) (he : 0 < e) :
    Density (density i e) ∧ (∃ K, LipschitzOnWith K (density i e) (Icc 0 1)) ∧
    (Astar ν i)^i.j < expense ν i (density i e) := by
  rw [density_two]
  have hd := i.normalized_density zero_lt_two he
  exact ⟨hd,i.normalized_lip zero_lt_two he,hd.strict_cost i hν⟩

theorem vanishing (i : Kind) (hν : 0 < ν) :
    Tendsto (fun e => expense ν i (density i e)) (𝓝[>] 0) (𝓝 ((Astar ν i)^i.j)) := by
  have ht : Tendsto (fun e : ℝ => ν/2*e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun _ h => mul_pos (half_pos hν) h⟩
    have hn := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul (ν/2)
    rw [mul_zero] at hn
    exact hn
  apply ((i.normalized_limit hν).comp ht).congr'
  exact small_pos.mono fun _ h => (expense_eq i hν h).symm

theorem fixed (i : Kind) (hν : 0 < ν) :
    (Astar ν i)^i.j < expense ν i (density i (1/2000)) ∧
    Tendsto (fun e => expense ν i (density i e)) (𝓝[>] 0) (𝓝 ((Astar ν i)^i.j)) :=
  ⟨(cost i hν (by norm_num : (0:ℝ) < 1/2000)).2.2,vanishing i hν⟩

end Smoothing

end Switching.Two
