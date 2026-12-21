module
public import MCSSStatementBase

public import SharpTest

@[expose] public section

/-! The two crossings of each intermediate level give the factor two. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem MomentTest.occupation {f g : ℝ → ℝ → ℝ} (D : MomentTest f g)
    (J : Shape F k) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z R : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → PeakQ J L R w →
      2*L*g R R ≤ J.ν*w.active (fun q => f R (|q.1|/L)) + ε*L := by
  obtain ⟨δ,hδ,ha⟩ := D.smooth J.cover (show 0 < ε/8 by positivity)
  obtain ⟨M,hM,hb⟩ := D.pointwise J hδ (show 0 < ε/8 by positivity)
  have hc := J.cpos
  have hk := J.order
  filter_upwards [hb,small_pow (M*J.cap) (show 0 < ε/2*J.c₀^2 by positivity)
    (by omega : 5 < 2*k+1)] with L hL hL' C z R w hw hR
  let f₀ := fun q : State => f R (|q.1|/L)
  let B := M/(J.c₀^2*L^4)
  let χ := fun u q => J.ν*(wt u*f₀ q)+ε/8+B*(wt u*errSq q)
  have hf : Continuous f₀ :=
    (D.cont_f R).comp (continuous_fst.abs.div_const L)
  have hφ (u : ℝ) : Continuous (χ u) :=
    ((continuous_const.mul (continuous_const.mul hf)).add continuous_const).add
      (continuous_const.mul (continuous_const.mul cont_err))
  have hξ := ((J.alongY L).comp (D.diff hδ R)).const_mul L
  have hp := hξ.peak w hφ ((hw.tube.and hR.bound).imp
    (fun q h u hu => hL R hR.mem q h.1 h.2 u (hw.pc hu)))
  obtain ⟨q,hq,hq'⟩ := hR.peak _ hp
  rw [hq',show J.scaleY L 0 = 0 by simp [Shape.scaleY],
    show J.scaleY L (0,0,z) = 0 by simp [Shape.scaleY],
    show regular f δ R 0 = 0 by simp [regular],mul_zero,sub_zero,sub_zero] at hq
  unfold χ at hq
  rw [w.total_add (φ := fun u q => J.ν*(wt u*f₀ q)+ε/8)
    (ψ := fun u q => B*(wt u*errSq q))
    (fun _ => (continuous_const.mul (continuous_const.mul hf)).add continuous_const)
    (fun _ => continuous_const.mul (continuous_const.mul cont_err)),
    w.total_add (φ := fun u q => J.ν*(wt u*f₀ q)) (ψ := fun _ _ => ε/8)
    (fun _ => continuous_const.mul (continuous_const.mul hf)) (fun _ => continuous_const),
    w.total_const,w.total_mul,w.total_mul,hw.time] at hq
  change 2*(L*regular f δ R (R^2)) ≤ J.ν*w.active f₀+2*L*(ε/8)+B*w.energy at hq
  have hLp := hw.pos
  have hB : B*w.energy ≤ ε/2*L := by
    unfold B
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hL',mul_le_mul_of_nonneg_left hw.energy hM.le]
  change 2*L*g R R ≤ J.ν*w.active f₀+ε*L
  linarith only [hq,hB,mul_le_mul_of_nonneg_left (ha R hR.mem) hLp.le]

end Switching.Two
