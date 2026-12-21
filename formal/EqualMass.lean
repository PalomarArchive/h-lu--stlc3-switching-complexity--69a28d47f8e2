module
public import MCSSStatementBase

public import TurnRatio

@[expose] public section

/-! The common mesh formula in simulate.py and simulate_affine.py, interpreted in exact real arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Smoothing
open Set Filter Metric MeasureTheory
open scoped Topology
variable {e a b t : ℝ} {i : Kind} {p n : ℕ}

def node (i : Kind) (e t : ℝ) :=
  let m := 1+i.α
  let low := e^m
  let span := (1+e)^m-low
  (low+span*t)^(1/m)-e

theorem node_zero (i : Kind) (he : 0 < e) : node i e 0 = 0 := by
  have hp := i.αpos
  simp [node,one_div,Real.rpow_rpow_inv he.le (by positivity : (1+i.α) ≠ 0)]

theorem node_one (i : Kind) (he : 0 < e) : node i e 1 = 1 := by
  have hp := i.αpos
  simp [node,one_div,Real.rpow_rpow_inv (by positivity : 0 ≤ 1+e)
    (by positivity : (1+i.α) ≠ 0)]

theorem node_strict (i : Kind) (he : 0 < e) : StrictMonoOn (node i e) (Icc 0 1) := by
  intro x hx y _ hxy
  have hp := i.αpos
  have hs := sub_pos.mpr (Real.rpow_lt_rpow he.le (by linarith : e < 1+e)
    (by positivity : 0 < 1+i.α))
  have h₀ := hx.1
  unfold node
  dsimp only
  apply sub_lt_sub_right
  apply Real.rpow_lt_rpow _ _ (by positivity)
  · positivity
  exact add_lt_add_right (mul_lt_mul_of_pos_left hxy hs) _

theorem primitive (i : Kind) (he : 0 < e) (ha : 0 ≤ a) :
    (∫ u in (0:ℝ)..a, (u+e)^i.α) = ((a+e)^(1+i.α) - e^(1+i.α))/(1+i.α) := by
  have h₁ : e ≤ a+e := le_add_of_nonneg_left ha
  have hc := Real.continuous_rpow_const i.αpos.le
  rw [intervalIntegral.integral_comp_add_right (fun x => x^i.α) e,zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₁ i.cont_anti.continuousOn
      (fun x hx => i.danti (he.trans hx.1)) (hc.intervalIntegrable _ _),
    i.anti_mem (he.le.trans h₁),i.anti_mem he.le,Real.rpow_add (he.trans_le h₁),
    Real.rpow_add he,Real.rpow_one,Real.rpow_one]
  ring

theorem node_mass (i : Kind) (he : 0 < e) (ht : t ∈ Icc 0 1) :
    (∫ u in (0:ℝ)..node i e t, (u+e)^i.α) = t * ∫ u in (0:ℝ)..1, (u+e)^i.α := by
  have hp := i.αpos
  have hs := sub_pos.mpr (Real.rpow_lt_rpow he.le (by linarith : e < 1+e)
    (by positivity : 0 < 1+i.α))
  have h₀ := ht.1
  have hx : 0 ≤ node i e t := (node_zero i he).symm.le.trans
    ((node_strict i he).monotoneOn (left_mem_Icc.mpr zero_le_one) ht h₀)
  rw [primitive i he hx,primitive i he zero_le_one]
  unfold node
  dsimp only
  rw [sub_add_cancel,one_div,Real.rpow_inv_rpow (by positivity) (by positivity)]
  ring

theorem equal_mass (i : Kind) (he : 0 < e) (hp : p < n) :
    (∫ u in node i e (p/n:ℝ)..node i e (((p:ℝ)+1)/n), (u+e)^i.α) =
      (∫ u in (0:ℝ)..1, (u+e)^i.α)/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : (p/n:ℝ) ∈ Icc 0 1 := ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hp.le)⟩
  have h₂ : ((p:ℝ)+1)/n ∈ Icc 0 1 := ⟨by positivity,(div_le_one hn).mpr
    (by exact_mod_cast (show p+1 ≤ n by omega))⟩
  have hc : Continuous (fun u => (u+e)^i.α) :=
    (Real.continuous_rpow_const i.αpos.le).comp (continuous_id'.add continuous_const)
  rw [← add_right_inj (∫ u in (0:ℝ)..node i e (p/n:ℝ), (u+e)^i.α),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),node_mass i he h₁,node_mass i he h₂]
  ring

end Switching.Two.Smoothing
