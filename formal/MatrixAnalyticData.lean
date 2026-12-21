module
public import MCSSStatementBase

public import MatrixAnalytic

@[expose] public section

/-! Analytic dependence of the signed chart and its physical rates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → Mat} {e w v : E → ℝ} {q : E}

theorem analytic_entry (ha : AnalyticAt ℝ A q) (i j : Fin 4) :
    AnalyticAt ℝ (fun t => A t i j) q :=
  ((elem i j).analyticAt _).comp ha

theorem analytic_read (ha : AnalyticAt ℝ A q) (he : AnalyticAt ℝ e q)
    (hw : AnalyticAt ℝ w q) (i : Fin 4) : AnalyticAt ℝ (fun t => read (A t) i (e t) (w t)) q := by
  have h₀ := analytic_entry ha i 0
  have h₂ := analytic_entry ha i 2
  have h₃ := analytic_entry ha i 3
  unfold read f
  fun_prop

theorem analytic_base (he : AnalyticAt ℝ e q) (hw : AnalyticAt ℝ w q) :
    AnalyticAt ℝ (fun t => base (e t) (w t)) q := by unfold base f; fun_prop

theorem analytic_K (ha : AnalyticAt ℝ A q) (he : AnalyticAt ℝ e q) :
    AnalyticAt ℝ (fun t => K (A t) (e t)) q := by
  have hh (i : Fin 4) := analytic_read ha he (analyticAt_const (v := 0)) i
  unfold K base f fp dy dz
  unfold f
  fun_prop

theorem analytic_J (ha : AnalyticAt ℝ A q) (he : AnalyticAt ℝ e q) :
    AnalyticAt ℝ (fun t => J (A t) (e t)) q := by
  have hh (i : Fin 4) := analytic_read ha he (analyticAt_const (v := 0)) i
  unfold J base dy f
  fun_prop

theorem analytic_chart (q : State) : AnalyticAt ℝ chart q := by
  have ha : AnalyticAt ℝ (fun t : State => inverse t.1) q :=
    (analytic_inverse q.1).comp (px.analyticAt q)
  have hh := analytic_read ha (py.analyticAt q) (pz.analyticAt q)
  exact (hh 1).prod ((hh 2).prod (hh 3))

theorem analytic_rates (hr : AnalyticAt ℝ v q) (he : AnalyticAt ℝ e q)
    (hw : AnalyticAt ℝ w q) (h : base (e q) (w q) ≠ 0) :
    AnalyticAt ℝ (fun t => D (v t) (e t) (w t)) q ∧
    AnalyticAt ℝ (fun t => G (v t) (e t) (w t)) q ∧
    AnalyticAt ℝ (fun t => H (v t) (e t) (w t)) q := by
  have hh := analytic_read ((analytic_pulled _).comp hr) he hw
  have hd : AnalyticAt ℝ (fun t => D (v t) (e t) (w t)) q :=
    (hh 1).div (analytic_base he hw) h
  have hg : AnalyticAt ℝ (fun t => G (v t) (e t) (w t)) q := by
    have h₂ : AnalyticAt ℝ (fun t => dy (e t) (w t)) q := by unfold dy f; fun_prop
    exact (hh 2).add (h₂.mul hd)
  have h₃ : AnalyticAt ℝ (fun t => dz (e t) (w t)) q := by unfold dz f; fun_prop
  have hf : AnalyticAt ℝ (fun t => fp (e t)) q := by unfold fp; fun_prop
  exact ⟨hd,hg,((hh 3).add (h₃.mul hd)).sub (hf.mul hg)⟩

end Switching.Two.Affine.Flow
