module
public import MCSSStatementBase

public import MatrixExpansion

@[expose] public section

/-! The weighted expansions of the actual matrix functions, with
eta = u² v for arbitrary analytic u,v and u vanishing at q. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v a b c p s g j : E → ℝ} {q : E} {m n : ℕ}

theorem seriesX (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 9 (fun t => read (inverse (u t)) 1 (u t^2*v t) 0) (fun t => lowX (u t) (v t)) := by
  obtain ⟨w,hw,he⟩ := analyticC
  rw [← hz] at hw
  have hy : AnalyticAt ℝ (fun t => u t^2*v t) q := (hu.pow 2).mul hv
  refine ⟨fun t => restX (u t) (v t) + read (w (u t)) 1 (u t^2*v t) 0,
    (analytic_restX hu hv).add (analytic_read (hw.comp hu) hy analyticAt_const 1),?_⟩
  filter_upwards with t
  rw [he,add_read,splitX]
  ring

theorem gradeX (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 3 (fun t => read (inverse (u t)) 1 (u t^2*v t) 0)
      (fun t => u t) := by
  refine ((seriesX hu hz hv).trim hu (by decide : 3 ≤ 9)).chain ?_
  refine ⟨fun t => tailX (u t) (v t),analytic_tailX hu hv,?_⟩
  filter_upwards with t
  rw [leadX]

theorem seriesY (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 9 (fun t => read (inverse (u t)) 2 (u t^2*v t) 0) (fun t => lowY (u t) (v t)) := by
  obtain ⟨w,hw,he⟩ := analyticC
  rw [← hz] at hw
  have hy : AnalyticAt ℝ (fun t => u t^2*v t) q := (hu.pow 2).mul hv
  refine ⟨fun t => restY (u t) (v t) + read (w (u t)) 2 (u t^2*v t) 0,
    (analytic_restY hu hv).add (analytic_read (hw.comp hu) hy analyticAt_const 2),?_⟩
  filter_upwards with t
  rw [he,add_read,splitY]
  ring

theorem gradeY (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 3 (fun t => read (inverse (u t)) 2 (u t^2*v t) 0)
      (fun t => (v t-1/2)*u t^2) := by
  refine ((seriesY hu hz hv).trim hu (by decide : 3 ≤ 9)).chain ?_
  refine ⟨fun t => tailY (u t) (v t),analytic_tailY hu hv,?_⟩
  filter_upwards with t
  rw [leadY]

theorem seriesZ (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 9 (fun t => read (inverse (u t)) 3 (u t^2*v t) 0) (fun t => lowZ (u t) (v t)) := by
  obtain ⟨w,hw,he⟩ := analyticC
  rw [← hz] at hw
  have hy : AnalyticAt ℝ (fun t => u t^2*v t) q := (hu.pow 2).mul hv
  refine ⟨fun t => restZ (u t) (v t) + read (w (u t)) 3 (u t^2*v t) 0,
    (analytic_restZ hu hv).add (analytic_read (hw.comp hu) hy analyticAt_const 3),?_⟩
  filter_upwards with t
  rw [he,add_read,splitZ]
  ring

theorem gradeZ (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 3 (fun t => read (inverse (u t)) 3 (u t^2*v t) 0)
      (fun t => u t^2/2) := by
  refine ((seriesZ hu hz hv).trim hu (by decide : 3 ≤ 9)).chain ?_
  refine ⟨fun t => tailZ (u t) (v t),analytic_tailZ hu hv,?_⟩
  filter_upwards with t
  rw [leadZ]

theorem seriesJ (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 9 (fun t => J (pulled (u t)) (u t^2*v t)) (fun t => lowJ (u t) (v t)) := by
  obtain ⟨w,hw,he⟩ := analyticB
  rw [← hz] at hw
  have hy : AnalyticAt ℝ (fun t => u t^2*v t) q := (hu.pow 2).mul hv
  refine ⟨fun t => restJ (u t) (v t) + J (w (u t)) (u t^2*v t),
    (analytic_restJ hu hv).add (analytic_J (hw.comp hu) hy),?_⟩
  filter_upwards with t
  rw [he,add_J,splitJ]
  ring

theorem gradeJ (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 3 (fun t => J (pulled (u t)) (u t^2*v t))
      (fun t => u t^1*(2+15*u t+4*u t*v t)) := by
  refine ((seriesJ hu hz hv).trim hu (by decide : 3 ≤ 9)).chain ?_
  refine ⟨fun t => tailJ (u t) (v t),analytic_tailJ hu hv,?_⟩
  filter_upwards with t
  rw [leadJ]
  ring

theorem seriesK (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 9 (fun t => K (pulled (u t)) (u t^2*v t)) (fun t => lowK (u t) (v t)) := by
  obtain ⟨w,hw,he⟩ := analyticB
  rw [← hz] at hw
  have hy : AnalyticAt ℝ (fun t => u t^2*v t) q := (hu.pow 2).mul hv
  refine ⟨fun t => restK (u t) (v t) + K (w (u t)) (u t^2*v t),
    (analytic_restK hu hv).add (analytic_K (hw.comp hu) hy),?_⟩
  filter_upwards with t
  rw [he,add_K,splitK]
  ring

theorem gradeK (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 5 (fun t => K (pulled (u t)) (u t^2*v t))
      (fun t => u t^4*(3/2*(v t-3/2)^2)) := by
  refine ((seriesK hu hz hv).trim hu (by decide : 5 ≤ 9)).chain ?_
  refine ⟨fun t => tailK (u t) (v t),analytic_tailK hu hv,?_⟩
  filter_upwards with t
  rw [leadK]
  ring


theorem gradeG (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 3 (fun t => G (u t) (u t^2*v t) 0)
      (fun t => 2*u t+15*u t^2+4*u t^2*v t) := by
  have ha : AnalyticAt ℝ (fun t => base (u t^2*v t) 0) q :=
    analytic_base ((hu.pow _).mul hv) analyticAt_const
  have hd := base_expansion hu hv
  refine ((gradeJ hu hz hv).divide hd hu hz (by fun_prop) ha (by decide)).congr ?_ ?_
  · filter_upwards [ha.continuousAt.eventually_ne (show base (u q^2*v q) 0 ≠ 0 by simp [hz,base,f])] with t ht
    exact (numerator _ ht).2.symm
  filter_upwards with t
  ring

theorem gradeH (hu : AnalyticAt ℝ u q) (hz : u q = 0) (hv : AnalyticAt ℝ v q) :
    Expansion q u 5 (fun t => H₀ (u t) (u t^2*v t))
      (fun t => 3/2*(u t^2*v t-3/2*u t^2)^2) := by
  have ha : AnalyticAt ℝ (fun t => base (u t^2*v t) 0) q :=
    analytic_base ((hu.pow _).mul hv) analyticAt_const
  have hd := base_expansion hu hv
  refine ((gradeK hu hz hv).divide hd hu hz (by fun_prop) ha (by decide)).congr ?_ ?_
  · filter_upwards [ha.continuousAt.eventually_ne (show base (u q^2*v q) 0 ≠ 0 by simp [hz,base,f])] with t ht
    exact (numerator _ ht).1.symm
  filter_upwards with t
  ring

end Switching.Two.Affine.Flow
