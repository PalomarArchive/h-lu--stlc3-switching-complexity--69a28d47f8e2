module
public import MCSSStatementBase

public import LowAxis
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-! Local coordinates of a horizontal field. Time is multiplied by the signed initial speed, making the derivative at the origin the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

def chart (f : Plane → Plane) (q : Plane) : Plane :=
  flow f (q.1/(f 0).1, (0,q.2))

lemma chart_zero (hf : AnalyticAt ℝ f 0) : chart f 0 = 0 := by
  rw [chart,Prod.fst_zero,zero_div]
  exact flow_zero hf

lemma chart_reg (hf : AnalyticAt ℝ f 0) (h : Along f) :
    AnalyticAt ℝ (chart f) 0 ∧
    HasFDerivAt (chart f) (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap 0 := by
  let C : Plane →L[ℝ] ℝ := (f 0).1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
  let A := C.prod ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have he : chart f = flow f ∘ A := by
    funext x
    simp [chart,A,C,div_eq_inv_mul]
  rw [he]
  refine ⟨(flow_analytic hf).comp_of_eq (A.analyticAt _) (map_zero _),?_⟩
  have hd := (flow_analytic hf).differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt (flow f) (fderiv ℝ (flow f) 0) (A 0) := by rwa [map_zero]
  have h₁ := h.1
  convert hd'.comp 0 A.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,flow_tangent hf]
  ext <;> simp [C,A,h.2]
  field_simp

structure Rect (f : Plane → Plane) where
  along : Along f
  hf : AnalyticAt ℝ f 0
  coord : Plane → Plane
  reg : AnalyticAt ℝ coord 0
  zero : coord 0 = 0
  left : ∀ᶠ q in 𝓝 0, coord (chart f q) = q
  right : ∀ᶠ q in 𝓝 0, chart f (coord q) = q
  tangent : HasStrictFDerivAt coord (ContinuousLinearMap.id ℝ Plane) 0

lemma rect_exists (hf : AnalyticAt ℝ f 0) (h : Along f) : Nonempty (Rect f) := by
  obtain ⟨ha,hd⟩ := chart_reg hf h
  obtain ⟨g,hg,h₀,hr,hl⟩ := analytic_inverse ha hd
  rw [chart_zero hf] at hg h₀ hr
  have hs := ha.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  have hi : HasStrictFDerivAt (chart f)
      (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap (g 0) := by rwa [h₀]
  exact ⟨⟨h,hf,g,hg,h₀,hl,hr,HasStrictFDerivAt.of_local_left_inverse hg.continuousAt hi hr⟩⟩

lemma lim_zero {E H : Type} [TopologicalSpace E] [TopologicalSpace H] [Zero E] [Zero H]
    {g : E → H} (hg : ContinuousAt g 0) (h₀ : g 0 = 0) : Tendsto g (𝓝 0) (𝓝 0) := by
  simpa only [h₀] using hg.tendsto

lemma plane_lim {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) (h₀ : a 0 = 0) :
    Tendsto (fun r => (r,a r)) (𝓝 0) (𝓝 0) :=
  tendsto_id.prodMk_nhds (lim_zero ha.continuousAt h₀)

lemma axis_lim : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 0) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

lemma fst_lim : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
lemma snd_lim : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto

lemma order_half {x y : ℝ} (h : |x-y| ≤ 1/2 * |y|) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy,abs_le] at h
    constructor <;> constructor <;> intro <;> linarith
  rw [abs_of_nonpos hy,abs_le] at h
  constructor <;> constructor <;> intro <;> linarith

namespace Rect
variable (B : Rect f)

lemma lim : Tendsto B.coord (𝓝 0) (𝓝 0) :=
  lim_zero B.reg.continuousAt B.zero

lemma axis : ∀ᶠ y in 𝓝 0, B.coord (0,y) = (0,y) := by
  filter_upwards [axis_lim.eventually B.left,axis_lim.eventually (flow_start B.hf)] with y hl hs
  simpa only [chart,zero_div,hs] using hl

lemma diff : ∀ᶠ z in 𝓝 (0:Plane × Plane),
    ‖B.coord z.1 - B.coord z.2 - (z.1-z.2)‖ ≤ 1/2 * ‖z.1-z.2‖ :=
  B.tangent.isLittleO.def (by norm_num)

lemma sign : ∀ᶠ q in 𝓝 (0:Plane),
    (0 < (B.coord q).1 ↔ 0 < q.1) ∧ ((B.coord q).1 < 0 ↔ q.1 < 0) := by
  have ht : Tendsto (fun q : Plane => (q,((0:ℝ),q.2))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (axis_lim.comp snd_lim)
  filter_upwards [ht.eventually B.diff,snd_lim.eventually B.axis] with q hd he
  simp [he,Prod.norm_def] at hd
  exact order_half (by simpa using hd.1)

def height (q : Plane) := (B.coord q).2
def time (q : Plane) := (B.coord q).1/(f 0).1

lemma height_zero : B.height 0 = 0 := by simp [height,B.zero]
lemma height_reg : AnalyticAt ℝ B.height 0 := (analytic_snd _).comp B.reg
lemma height_lim : Tendsto B.height (𝓝 0) (𝓝 0) := snd_lim.comp B.lim
lemma height_deriv : HasFDerivAt B.height (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
  B.tangent.hasFDerivAt.snd

lemma time_lim : Tendsto B.time (𝓝 0) (𝓝 0) := by
  have ht := (fst_lim.comp B.lim).div_const (f 0).1
  rw [zero_div] at ht
  exact ht

lemma forward (hT : 0 < T) : ∀ᶠ q in 𝓝 (0:Plane), 0 < q.1*(f 0).1 →
    ∃ s : Arc f (0,B.height q) q, s.h < T := by
  have ht := B.time_lim.prodMk_nhds (axis_lim.comp B.height_lim)
  filter_upwards [B.sign,B.right,B.time_lim.eventually (gt_mem_nhds hT),
    ht.eventually (flow_forward B.hf)] with q hs he hl ha hp
  have hpos : 0 < B.time q := by
    rcases mul_pos_iff.mp hp with h|h
    · exact div_pos (hs.1.mpr h.1) h.2
    exact div_pos_of_neg_of_neg (hs.2.mpr h.1) h.2
  have hd : ∃ s : Arc f (0,B.height q) (chart f (B.coord q)), s.h = B.time q := ha hpos
  rw [he] at hd
  obtain ⟨s,h⟩ := hd
  exact ⟨s,h.trans_lt hl⟩

lemma backward (hT : 0 < T) : ∀ᶠ q in 𝓝 (0:Plane), q.1*(f 0).1 < 0 →
    ∃ s : Arc f q (0,B.height q), s.h < T := by
  have ht := B.time_lim.prodMk_nhds (axis_lim.comp B.height_lim)
  filter_upwards [B.sign,B.right,B.time_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr hT)),
    ht.eventually (flow_back B.hf)] with q hs he hl ha hp
  have hneg : B.time q < 0 := by
    rcases mul_neg_iff.mp hp with h|h
    · exact div_neg_of_pos_of_neg (hs.1.mpr h.1) h.2
    exact div_neg_of_neg_of_pos (hs.2.mpr h.1) h.2
  have hd : ∃ s : Arc f (chart f (B.coord q)) (0,B.height q), s.h = -B.time q := ha hneg
  rw [he] at hd
  obtain ⟨s,h⟩ := hd
  exact ⟨s,h.trans_lt (by linarith)⟩

end Rect

end Switching.Low

