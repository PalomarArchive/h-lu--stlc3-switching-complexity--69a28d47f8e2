module

public import AuxSeed.MatrixWeighted

@[expose] public section

/-! Appendix B, formula for the eighth coefficient. The remainder is
analytic in all parameters, including the coefficient being optimized. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v a b c p s g j : E → ℝ} {q : E} {m n : ℕ}

theorem varying (hu : AnalyticAt ℝ u q) (hz : u q = 0)
    (hh : AnalyticAt ℝ a q) (hl : AnalyticAt ℝ b q) :
    Expansion q u 9 (fun t => H₀ (u t) (theta (u t) (a t) (b t)))
      (fun t => sixth (a t)*u t^6+seventh (a t) (b t)*u t^7+eighth (a t) (b t)*u t^8) := by
  let v := fun t => parameter (u t) (a t) (b t)
  let h := fun t => sixth (a t) + seventh (a t) (b t)*u t + eighth (a t) (b t)*u t^2
  have hv : AnalyticAt ℝ v q := by unfold v parameter; fun_prop
  have hg : AnalyticAt ℝ h q := by unfold h sixth seventh eighth; fun_prop
  have ha : AnalyticAt ℝ (fun t => base (u t^2*v t) 0) q :=
    analytic_base ((hu.pow _).mul hv) analyticAt_const
  have hs : Expansion q u 9 (fun t => lowK (u t) (v t)) (fun t => u t^6*h t) := by
    refine ⟨fun t => levelTail (u t) (a t) (b t),analytic_levelTail hu hh hl,?_⟩
    filter_upwards with t
    unfold v h
    rw [split_level]
    ring
  have hd := base_expansion hu hv
  refine (((seriesK hu hz hv).chain hs).divide hd hu hz hg ha (by decide)).congr ?_ ?_
  · filter_upwards [ha.continuousAt.eventually_ne
      (show base (u q^2*v q) 0 ≠ 0 by simp [hz,base,f])] with t ht
    rw [theta_eq]
    exact (numerator _ ht).1.symm
  filter_upwards with t
  unfold h
  ring

theorem optimal_curve (hu : AnalyticAt ℝ u q) (hz : u q = 0)
    (hl : AnalyticAt ℝ b q) :
    Expansion q u 9 (fun t => H₀ (u t) (theta (u t) 19 (b t)))
      (fun t => optimal (b t)*u t^8) := by
  refine (varying hu hz (analyticAt_const (v := 19)) hl).congr (.of_forall fun _ => rfl) ?_
  filter_upwards with t
  simp [sixth,seventh,optimum_eq]

theorem affjet (l : ℝ) :
    (fun r => H₀ r (3/2*r^2+19*r^3+l*r^4) -
      (3/2*(l+2549/16)^2-369589791/1120)*r^8) =O[𝓝 (0:ℝ)] (fun r => r^9) :=
  (optimal_curve (analyticAt_id (𝕜 := ℝ) (z := (0:ℝ))) rfl (analyticAt_const (v := l))).bigO

theorem minimizing : IsLeast (Set.range optimal) (-gain) := by
  refine ⟨⟨best,by norm_num [best,optimal]⟩,?_⟩
  rintro _ ⟨l,rfl⟩
  unfold optimal
  nlinarith [sq_nonneg (l+2549/16)]

def curve (r : ℝ) := theta r 19 best
def X (r : ℝ) := (surface r (curve r)).1
def Z (r : ℝ) := (surface r (curve r)).2.2
def Hcurve (r : ℝ) := H₀ r (curve r)
def Gcurve (r : ℝ) := G r (curve r) 0

theorem level_value :
    Expansion 0 id 9 Hcurve (fun r => -gain*r^8) := by
  refine (optimal_curve (analyticAt_id (𝕜 := ℝ) (z := (0:ℝ))) rfl
    (analyticAt_const (v := best))).congr (.of_forall fun _ => rfl) ?_
  filter_upwards with t
  norm_num [optimal,best]

end ProofSeedSwitching.Two.Affine.Flow
