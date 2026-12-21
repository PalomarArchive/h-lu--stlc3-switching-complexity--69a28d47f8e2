module
public import MCSSStatementBase

public import LowDistance

@[expose] public section

/-! Leading term of the forcing evaluated at the moving abscissa. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i j l : ι}
  {a d b g σ : ℝ → ℝ} {k n : ℕ} {c K A B t r T : ℝ}


def quarter : Filter Plane := 𝓝[{p : Plane | 0 ≤ p.1 ∧ 0 < p.2}] 0

lemma quarter_lim : quarter ≤ 𝓝 0 := nhdsWithin_le_nhds

lemma quarter_sign : ∀ᶠ p : Plane in quarter, 0 ≤ p.1 ∧ 0 < p.2 := self_mem_nhdsWithin

lemma quarter_small {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ p : Plane in quarter, P p.1 p.2)
    (hs : Tendsto σ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 (σ r), P s r := by
  have hh := eventually_nhdsWithin_iff.mp h
  have he := small_rectangle (P := fun s r => 0 ≤ s → P s r)
    (hh.mono fun _ he hr hs => he ⟨hs,hr⟩) hs
  exact he.mono fun _ hh' _ ht => hh' _ ht ht.1

lemma horizontal_ratio (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) :
    Tendsto (fun p : Plane => (insertFlow f a p.1 p.2).1/p.2) quarter (𝓝 1) := by
  obtain ⟨C,_,h⟩ := horizontal_rate hf hz ha
  have he := (fst_lim.mono_left quarter_lim).const_mul C
  rw [mul_zero] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [quarter_sign,h.filter_mono quarter_lim,he.eventually (gt_mem_nhds hε)]
    with p hp hh hε'
  rw [Real.dist_eq]
  exact (hh hp.1 hp.2).trans_lt hε'

lemma moved_abscissa (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a) :
    Tendsto (fun p : Plane => (insertFlow f a p.1 p.2).1) quarter (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(fst_lim.comp (insert_lim hf ha)).mono_left quarter_lim,?_⟩
  filter_upwards [quarter_sign,(insert_horizontal hf hz ha).filter_mono quarter_lim]
    with p hp hh
  exact (half_pos hp.2).trans_le (hh hp.2).1

lemma moved_power (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (ha : Flat a)
    (hg : Tendsto (fun u => g u/u^k) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun p : Plane => g (insertFlow f a p.1 p.2).1/p.2^k) quarter (𝓝 B) := by
  have h₀ := moved_abscissa hf hz ha
  have h := (hg.comp h₀).mul ((horizontal_ratio hf hz ha).pow k)
  rw [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [tendsto_nhdsWithin_iff.mp h₀ |>.2] with p hp
  have hpos : 0 < (insertFlow f a p.1 p.2).1 := hp
  simp only [Function.comp_apply,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos hpos k).ne']

lemma paired_time (hσ : Tendsto σ (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun r => (σ r,r)) (𝓝[>] 0) quarter := by
  have ht := tendsto_nhdsWithin_iff.mp hσ
  exact tendsto_nhdsWithin_iff.mpr
    ⟨ht.1.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds),
      (ht.2.and pos_right).mono fun _ hh => ⟨le_of_lt hh.1,hh.2⟩⟩

end Switching.Low

