module
public import MCSSStatementBase

public import GraphCompare
public import PaperTaylor

@[expose] public section

/-! A uniform bound by |x|^n for a joint analytic function gives
analytic divisibility by x^n, also with a free second parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Switching.Two.Affine.Graph
open Set Metric Filter _root_.Switching.Two.Affine.Flow
open scoped Topology Asymptotics
variable {p : Plane} {q : State} {r s t η x e w z K M A R : ℝ}


theorem divide_first {A : Plane → ℝ} (ha : AnalyticAt ℝ A 0) :
    ∃ B : Plane → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ q in 𝓝 (0:Plane),
      A q = A (0,q.2)+q.1*B q := by
  let L : Plane →L[ℝ] Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hl : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro q
    rw [one_mul]
    exact norm_prod_le_iff.mpr ⟨by change ‖(0:ℝ)‖ ≤ ‖q‖; simp, norm_snd_le q⟩
  have he : ‖((1,0):Plane)‖ ≤ 1 := by simp
  have hx (p : Plane) : p-L p = p.1 • ((1,0):Plane) := by ext <;> simp [L]
  exact AnalyticDivision.factor ha hl he hx

theorem factor_bound {A : Plane → ℝ} {n : ℕ} (ha : AnalyticAt ℝ A 0)
    (hh : ∀ᶠ p in 𝓝 (0:Plane), p.1 ≠ 0 → |A p| ≤ M*|p.1|^n) :
    ∃ B : Plane → ℝ, AnalyticAt ℝ B 0 ∧ ∀ᶠ p in 𝓝 (0:Plane), A p = p.1^n*B p := by
  induction n generalizing A with
  | zero => exact ⟨A,ha,by simp⟩
  | succ n ih =>
    obtain ⟨B,hb,h⟩ := divide_first ha
    have ht : Tendsto (fun p : Plane => ((0,p.2):Plane)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
    have h₀ : ∀ᶠ p in 𝓝 (0:Plane), A (0,p.2) = 0 := by
      filter_upwards [ht.eventually ha.eventually_analyticAt,ht.eventually hh.eventually_nhds]
        with p hp hc
      have hs : Tendsto (fun t : ℝ => (t,p.2)) (𝓝[≠] 0) (𝓝 (0,p.2)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      have hu : Tendsto (fun t : ℝ => M*|t|^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
        have hi : ContinuousAt (fun t : ℝ => M*|t|^(n+1)) 0 := by fun_prop
        simpa using hi.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      have he : |A (0,p.2)| ≤ 0 := by
        apply le_of_tendsto_of_tendsto (hp.continuousAt.abs.tendsto.comp hs) hu
        filter_upwards [hs.eventually hc,self_mem_nhdsWithin] with t ht hn
        exact ht hn
      exact abs_nonpos_iff.mp he
    have he : ∀ᶠ p in 𝓝 (0:Plane), A p = p.1*B p := by
      filter_upwards [h,h₀] with p hp hz
      rw [hp,hz,zero_add]
    have hc : ∀ᶠ p in 𝓝 (0:Plane), p.1 ≠ 0 → |B p| ≤ M*|p.1|^n := by
      filter_upwards [hh,he] with p hp hq hn
      have hs := hp hn
      rw [hq,abs_mul,mul_comm,pow_succ,← mul_assoc] at hs
      exact le_of_mul_le_mul_right hs (abs_pos.mpr hn)
    obtain ⟨C,hC,hc'⟩ := ih hb hc
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hc'] with p hp hq
    rw [hp,hq,pow_succ]
    ring

end Switching.Two.Affine.Graph
