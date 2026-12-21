module
public import MCSSStatementBase

public import AnalyticDivision
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Convergence and evaluation of the divided series. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.AnalyticDivision
open Set Filter Metric
open scoped Topology NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : FormalMultilinearSeries ℝ E ℝ} {L : E →L[ℝ] E} {e x : E} {n : ℕ} {t : ℝ}

theorem radius_pos (hp : 0 < p.radius) (hL : ‖L‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    0 < (divided p L e).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  have h₀ : (0:ℝ≥0) < r := by exact_mod_cast hr
  have h₁ : (0:ℝ) < r := h₀
  have h₂ : (0:ℝ≥0∞) < ↑(r/2 : ℝ≥0) := by positivity
  refine h₂.trans_le ((divided p L e).le_radius_of_bound (C/r) ?_)
  intro n
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  calc
    _ ≤ ((n:ℝ)+1)*‖p (n+1)‖ * (↑(r/2 : ℝ≥0) : ℝ)^n :=
      mul_le_mul_of_nonneg_right (divided_norm _ hL he _) (by positivity)
    _ ≤ (2:ℝ)^n*‖p (n+1)‖ * (↑(r/2 : ℝ≥0) : ℝ)^n := by gcongr
    _ = ‖p (n+1)‖*(r:ℝ)^(n+1)/r := by
      rw [NNReal.coe_div,NNReal.coe_ofNat,div_pow,pow_succ]
      field_simp
    _ ≤ C/r := div_le_div_of_nonneg_right (hC _) h₁.le

theorem factor {f g : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hL : ‖L‖ ≤ 1) (he : ‖e‖ ≤ 1) (hg : ∀ x, x-L x = g x • e) :
    ∃ a : E → ℝ, AnalyticAt ℝ a 0 ∧ ∀ᶠ x in 𝓝 (0:E), f x = f (L x) + g x*a x := by
  obtain ⟨p,hp⟩ := hf
  let q := divided p L e
  have hq : HasFPowerSeriesAt q.sum q 0 :=
    ⟨_,q.hasFPowerSeriesOnBall (radius_pos hp.radius_pos hL he)⟩
  have ht : Tendsto L (𝓝 (0:E)) (𝓝 0) := by simpa using L.continuous.tendsto 0
  refine ⟨q.sum,hq.analyticAt,?_⟩
  filter_upwards [hp.eventually_hasSum,ht.eventually hp.eventually_hasSum,
    hq.eventually_hasSum] with x h₁ h₂ h₃
  simp only [zero_add] at h₁ h₂ h₃
  have hh := (hasSum_nat_add_iff' 1).mpr (h₁.sub h₂)
  have hz : (fun _ : Fin 0 => x) = fun _ => L x := funext fun i => Fin.elim0 i
  simp only [Finset.sum_range_one,hz,sub_self,sub_zero] at hh
  have hv := h₃.mul_left (g x)
  have ha : HasSum (fun n => p (n+1) (fun _ => x) - p (n+1) (fun _ => L x))
      (g x*q.sum x) := hv.congr_fun fun n => difference p (hg x) n
  exact sub_eq_iff_eq_add'.mp (hh.unique ha)

end Switching.AnalyticDivision
