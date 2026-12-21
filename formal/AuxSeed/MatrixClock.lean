module

public import AuxSeed.LocalClock
public import AuxSeed.MatrixTransport

@[expose] public section

/-! The exact chart of Appendix B transfers finite words in either
direction. Durations are strictly positive and control labels unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

theorem matrix_clocks : Accurate fields modes out ∧ Accurate modes fields back := by
  constructor
  · refine accurate_local (ω := fun q => 1-87*q.2.2)
      (fun j => Affine.analytic j 0) out_tangent.analytic
      (analyticAt_const.sub (analyticAt_const.mul (pz.analyticAt _))) (by norm_num) ?_
    filter_upwards [forward_equation,back_out] with p he hb
    simpa only [clock,hb] using he
  refine accurate_local (ω := fun q => (clock q)⁻¹) analytic_modes back_tangent.analytic
    (analytic_clock.inv (by simp)) (by simp) ?_
  filter_upwards [reverse_equation,clock_pos] with p he hp
  intro j
  rw [← he j,map_smul,inv_smul_smul₀ hp.ne']

theorem normal_equation (u : ℝ) (q : State) :
    act modes u q = (u,wt u * speedG q,wt u * speedH q) := by
  ext <;> simp [modes,act,wt]
  ring

end ProofSeedSwitching.Two.Affine.Flow
