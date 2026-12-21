module
public import MCSSStatementBase

public import TraceStrong
public import PaperActive
public import PaperRateBounds
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! A local scalar solution on the active clock. The cutoff only permits
applying global chain-rule lemmas to germs near the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}


theorem extend_curve (hψ : AnalyticAt ℝ ψ 0) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ f =ᶠ[𝓝 (0:ℝ)] ψ := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hψ.eventually_analyticAt
  let B : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let P := fun x => B x*x
  have hp : Differentiable ℝ P :=
    ((B.contDiff (n := 1)).differentiable (by simp)).mul differentiable_id
  refine ⟨ψ ∘ P,fun x => ?_,?_⟩
  · have hx : P x ∈ closedBall 0 r := by
      rcases le_total r (dist x 0) with he|he
      · simp [P,B.zero_of_le_dist he,hr.le]
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at ⊢
      rw [Real.dist_eq,sub_zero] at he
      unfold P
      rw [abs_mul,abs_of_nonneg B.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) B.le_one).trans he
    exact (h hx).differentiableAt.comp x (hp x)
  filter_upwards [closedBall_mem_nhds (0:ℝ) B.rIn_pos] with x hx
  simp [P,B.one_of_mem_closedBall hx]

def transverse (ψ : ℝ → ℝ) (p : State) := ψ p.1+p.2.1

structure ScalarRate (G : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (C : ℝ)
    (Y : State → ℝ) (v : ℝ → State → ℝ) : Prop where
  positive : 1 ≤ C
  origin : Y 0 = 0
  chain : Along G Y v
  valid : ∀ᶠ p in 𝓝 (0:State), Y p = transverse ψ p ∧
    |g p.1 (Y p)| ≤ C*(|p.1|+|Y p|) ∧ ∀ u, v u p = wt u*g p.1 (Y p)

theorem Normal.scalar_rate (N : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) :
    ∃ C Y v, ScalarRate (shadow (centered M ψ)) g ψ C Y v := by
  obtain ⟨C,r,hr⟩ := N.rate_bounds D₀
  obtain ⟨f,hf,he⟩ := extend_curve D₀.curve
  let Y := transverse f
  let G := shadow (centered M ψ)
  let v := fun u p => deriv f p.1*(act G u p).1 + (act G u p).2.1
  have h₀ : Y 0 = 0 := by simpa [Y,transverse,he.eq_of_nhds] using D₀.origin.1
  have hc : Continuous Y := (hf.continuous.comp continuous_fst).add (by fun_prop)
  refine ⟨C,Y,v,hr.constant,h₀,⟨hc,?_⟩,?_⟩
  · intro u a b w t ht
    exact ((hf _).hasDerivAt.comp t (w.dx t ht)).add (w.dy t ht)
  have hx : Tendsto (fun p : State => p.1) (𝓝 (0:State)) (𝓝 0) := continuous_fst.tendsto _
  have hy : Tendsto Y (𝓝 (0:State)) (𝓝 0) := h₀ ▸ hc.tendsto 0
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), |x| ≤ r := by
    simpa [mem_closedBall_zero_iff] using
      (eventually_mem_set.mpr (closedBall_mem_nhds (0:ℝ) hr.radius))
  filter_upwards [hx.eventually he,hx.eventually he.deriv,hx.eventually ht,
    hy.eventually ht,(N.horizontal_legs D₀).1] with p hp hd hu hw ha
  refine ⟨by simp [Y,transverse,hp],?_,?_⟩
  · simpa [D₀.slope.1] using hr.lip p.1 (Y p) 0 0 hu hw
      (by simpa using hr.radius.le) (by simpa using hr.radius.le)
  intro u
  unfold v G
  rw [(ha u).1,(ha u).2,hd]
  unfold Y transverse
  rw [hp]
  ring

theorem ScalarRate.control (H₀ : ScalarRate G g ψ C Y v)
    (hG : ∀ j, ContinuousAt (G j) 0) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {α₀ : Alphabet} {p₀ : State} (w : Trip G α₀ 0 p₀),
      (∀ {u}, α₀ u → PC u) → w.time ≤ 2*L → w.clock = L →
      ∀ r : ℝ, w.On (fun p => |p.1| ≤ r) →
      w.On (fun p => Y p = transverse ψ p ∧ |Y p| ≤ 2*C*L*r ∧
        ∀ u, v u p = wt u*g p.1 (Y p)) ∧
      ∀ {s s' p p'}, w.Trace s p → w.Trace s' p' →
        |transverse ψ p-transverse ψ p'| ≤ 2*C*r*|s-s'| := by
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp H₀.valid
  obtain ⟨δ,hδ,hs⟩ := short_stays hG hR
  have hc := zero_lt_one.trans_le H₀.positive
  filter_upwards [small_pos,small_mul 2 hδ,small_mul C (by norm_num : (0:ℝ) < 1/2)]
    with L hL h₁ h₂ α₀ p₀ w hw ht he r hx
  have hf := (hs hw w (by simpa using hδ.le) (ht.trans h₁.le)).imp
    (fun p hp => hb (mem_closedBall_zero_iff.mpr hp))
  obtain ⟨m,hm,hm'⟩ := w.max H₀.chain.cont.abs
  have hp : 0 ≤ m := (abs_nonneg (Y 0)).trans hm.left
  have hr : 0 ≤ r := (abs_nonneg (0:State).1).trans hx.left
  have h₃ {s s' : ℝ} {p p' : State} (ha : w.Trace s p) (ha' : w.Trace s' p') :
      |Y p-Y p'| ≤ C*(r+m)*|s-s'| := by
    have hb₁ := H₀.chain.trace (ν := C*(r+m)) hw (((hf.and hx).and hm).imp (fun p h u hu => by
      rw [h.1.1.2.2 u,abs_mul,abs_of_nonneg (wt_mem (hw hu)).1,add_zero,zero_mul,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.1.1.2.1.trans
        (mul_le_mul_of_nonneg_left (add_le_add h.1.2 h.2) hc.le)) (wt_mem (hw hu)).1))
      (le_refl (0:ℝ)) (le_refl (0:ℝ)) ha ha'
    simpa using hb₁
  have h₄ : m ≤ C*(r+m)*L := by
    apply hm'
    apply Trip.trace_cover
    intro s p ha
    have hi := ha.mem hw
    rw [he] at hi
    have hh := h₃ ha w.initial
    rw [H₀.origin,sub_zero,sub_zero,abs_of_nonneg hi.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have h₅ : m ≤ 2*C*L*r := by linarith only [h₄,mul_le_mul_of_nonneg_right h₂.le hp]
  have h₆ : m ≤ r := h₅.trans (by linarith only [mul_le_mul_of_nonneg_right h₂.le hr])
  refine ⟨(hf.and hm).imp (fun p hp => ⟨hp.1.1,hp.2.trans h₅,hp.1.2.2⟩),?_⟩
  intro s s' p p' ha ha'
  rw [← (ha.on hf).1,← (ha'.on hf).1]
  exact (h₃ ha ha').trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left h₆ hc.le]) (abs_nonneg _))

end Switching.Two.Paper
