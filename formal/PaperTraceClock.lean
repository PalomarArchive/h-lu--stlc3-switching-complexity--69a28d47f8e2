module
public import MCSSStatementBase

public import PaperTraceRate

@[expose] public section

/-! The comparison equation as a differential equation in active time.
The statement also covers jumps at the endpoints of the interval. -/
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


def scaledY (ψ : ℝ → ℝ) (c L : ℝ) (w : Trip G α₀ 0 p₀) (t : ℝ) :=
  transverse ψ (w.read (L*t))/(c*L^2)

theorem Horizontal.scaled_diff (H₀ : Horizontal G g ψ) (hψ : AnalyticAt ℝ ψ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ {α₀ : Alphabet} {p₀ : State} (w : Trip G α₀ 0 p₀),
      w.On (fun p => ‖p‖ ≤ r) → ∀ {L : ℝ}, 0 < L → w.clock = L → ∀ c : ℝ, 0 < c →
      ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (scaledY ψ c L w)
        (g (w.read (L*t)).1 (transverse ψ (w.read (L*t)))/(c*L)) t := by
  have hx : Tendsto (fun p : State => p.1) (𝓝 (0:State)) (𝓝 0) := continuous_fst.tendsto _
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (H₀.and (hx.eventually hψ.eventually_analyticAt))
  refine ⟨r,hr,?_⟩
  intro α₀ p₀ w hw L hL he c hc
  have hd := w.read_ae hL 0
  simp only [zero_add,he] at hd
  filter_upwards [hd] with t ht hₜ
  let p := w.read (L*t)
  have hi : L*t ∈ Ioo 0 L :=
    ⟨mul_pos hL hₜ.1,mul_lt_of_lt_one_right hL hₜ.2⟩
  obtain ⟨u,_,hu,hd⟩ := ht hi
  have hp := w.read_trace (s := L*t) (by rw [he]; exact Ioo_subset_Icc_self hi)
  obtain ⟨ha,hb⟩ := h (mem_closedBall_zero_iff.mpr (hp.on hw))
  have h₁ : HasDerivAt (fun x => (w.read (L*x)).1) (L/wt u*(act G u p).1) t :=
    px.hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ : HasDerivAt (fun x => (w.read (L*x)).2.1) (L/wt u*(act G u p).2.1) t :=
    py.hasFDerivAt.comp_hasDerivAt _ hd
  have h₃ := ((hb.differentiableAt.hasDerivAt.comp t h₁).add h₂).div_const (c*L^2)
  change HasDerivAt (scaledY ψ c L w)
    ((deriv ψ p.1*(L/wt u*(act G u p).1)+L/wt u*(act G u p).2.1)/(c*L^2)) t at h₃
  convert h₃ using 1
  change g p.1 (transverse ψ p)/(c*L) = _
  rw [(ha u).1,(ha u).2]
  unfold transverse p
  field_simp
  ring

theorem Data.cubic_bound (D₀ : Data g H ψ k c ν ν₁ β d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ L →
      |ψ x-c*x^2| ≤ C*L^3 := by
  obtain ⟨a,ha,he⟩ := D₀.leading
  have h₀ : |a 0| < |a 0|+1 := by linarith
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.and (ha.continuousAt.abs.eventually (gt_mem_nhds h₀)))
  refine ⟨|a 0|+1,by positivity,?_⟩
  filter_upwards [small_lt hr] with L hL x hx
  obtain ⟨h₁,h₂⟩ := hb (mem_closedBall_zero_iff.mpr (show ‖x‖ ≤ r from hx.trans hL.le))
  rw [h₁,id_eq,add_sub_cancel_left,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul (le_of_lt h₂) (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity) (by positivity)

structure ScalarRead (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (c ν L K : ℝ) (w : Trip G α₀ 0 p₀) : Prop where
  clock : w.clock = L
  x : w.On (fun p => |p.1| ≤ L)
  growth : ∀ r : ℝ, w.On (fun p => |p.1| ≤ r) →
    w.On (fun p => |transverse ψ p| ≤ K*L*r)
  lip : ∀ {s s' p p'}, w.Trace s p → w.Trace s' p' →
    |transverse ψ p-transverse ψ p'| ≤ K*L*|s-s'|
  cubic : w.On (fun p => |ψ p.1-c*p.1^2| ≤ K*L^3)
  rate : w.On (fun p => |g p.1 (transverse ψ p)-2*c*ν*p.1| ≤ K*L^2)
  diff : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (scaledY ψ c L w)
    (g (w.read (L*t)).1 (transverse ψ (w.read (L*t)))/(c*L)) t

theorem Normal.scalar_read (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J : Shape (centered M ψ) k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {α₀ : Alphabet} {p₀ : State}
      (w : Trip (shadow (centered M ψ)) α₀ 0 p₀),
      (∀ {u}, α₀ u → PC u) → w.time = 2*L → p₀.1 = 0 → ScalarRead g ψ c ν L K w := by
  obtain ⟨C,Y,v,h⟩ := N.scalar_rate D₀
  obtain ⟨C₁,r₁,h₁⟩ := N.rate_bounds D₀
  obtain ⟨C₂,h₂,hc⟩ := D₀.cubic_bound
  obtain ⟨R,hR,hd⟩ := (N.horizontal_legs D₀).1.scaled_diff D₀.curve
  have hG := fun j => (J.comparison.smooth j).continuousAt
  obtain ⟨δ,hδ,hs⟩ := short_stays hG (lt_min hR J.comparison.pos)
  have hC := zero_lt_one.trans_le h.positive
  have hC₁ := zero_lt_one.trans_le h₁.constant
  let K := 2*C+C₂+C₁*(1+2*C)
  have hK : 2*C ≤ K := by unfold K; linarith only [h₂,show 0 < C₁*(1+2*C) by positivity]
  have hK' : C₂ ≤ K := by unfold K; linarith only [hC,show 0 < C₁*(1+2*C) by positivity]
  refine ⟨K,h₂.trans_le hK',?_⟩
  filter_upwards [h.control hG,hc,small_pos,small_mul 2 hδ,small_lt h₁.radius,
    small_mul (2*C) one_pos] with L h₃ h₄ hL ht hr h₅ α₀ p₀ w hw he hx
  have hv := hs hw w (by simpa using hδ.le) (he.le.trans ht.le)
  obtain ⟨ha,hb⟩ := w.half_clock J.comparison hw (hv.imp fun _ hp => hp.trans (min_le_right _ _)) hx he
  obtain ⟨h₆,h₇⟩ := h₃ w hw he.le ha L hb
  refine ⟨ha,hb,?_,?_,hb.imp (fun p hp => (h₄ _ hp).trans
    (mul_le_mul_of_nonneg_right hK' (by positivity))),?_,
    hd w (hv.imp fun _ hp => hp.trans (min_le_left _ _)) hL ha c D₀.signs.1⟩
  · intro r h'
    have hr' : 0 ≤ r := (abs_nonneg (0:State).1).trans h'.left
    exact (h₃ w hw he.le ha r h').1.imp (fun p hp => by
      rw [← hp.1]
      exact hp.2.1.trans (by gcongr))
  · intro s s' p p' hh hh'
    exact (h₇ hh hh').trans (by gcongr)
  apply (hb.and h₆).imp
  intro p hp
  rw [← hp.2.1]
  have hy : |Y p| ≤ r₁ := hp.2.2.1.trans ((mul_le_of_le_one_left hL.le h₅.le).trans hr.le)
  have hi := h₁.expansion (x := p.1) (z := 0) (a := 0) hr.le hp.1
    (by simpa using hL.le) (by simpa using hL.le) hy
  rw [D₀.slope.1,sub_zero,sub_zero,sub_zero] at hi
  have hj := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ C₁*L by positivity)
  have hm := mul_le_mul_of_nonneg_left hp.2.2.1 hC₁.le
  unfold K
  linarith only [hi,hj,hm,show 0 ≤ (2*C+C₂)*L^2 by positivity]

end Switching.Two.Paper
