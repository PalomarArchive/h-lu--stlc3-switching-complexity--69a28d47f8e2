import PaperExtend

/-! Subtract the actual analytic reference curve ψ, without changing
the abscissa, the vertical coordinate, or the time assigned to a leg. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}


theorem Data.origin (D : Data g H ψ k c ν ν₁ β d) :
    ψ 0 = 0 ∧ deriv ψ 0 = 0 ∧ deriv (deriv ψ) 0 = 2*c := by
  have hd := Expansion.differentiate (n := 2) D.leading (by fun_prop)
  have h' : deriv (fun t : ℝ => c*t^2) = fun t => 2*c*t := by
    ext t
    have he := ((hasDerivAt_id' t).pow 2 |>.const_mul c).deriv
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at he
    rw [he]
    ring
  rw [h'] at hd
  have hs := Expansion.differentiate (n := 1) hd (by fun_prop)
  refine ⟨by simpa using D.leading.value rfl (by decide),
    by simpa using hd.value rfl (by decide),?_⟩
  rw [hs.value rfl (by decide)]
  simp

def slide (ψ : ℝ → ℝ) (p : State) : State := (p.1,p.2.1+ψ p.1,p.2.2)

def centered (M : Pair) (ψ : ℝ → ℝ) : Pair := fun j p =>
  let v := M j (slide ψ p)
  (v.1,v.2.1-deriv ψ p.1*v.1,v.2.2)

@[simp] theorem slide_left (ψ : ℝ → ℝ) (p : State) : slide ψ (slide (-ψ) p) = p := by
  simp [slide]
@[simp] theorem slide_right (ψ : ℝ → ℝ) (p : State) : slide (-ψ) (slide ψ p) = p := by
  simp [slide]

theorem slide_derivative {p : State} {s : ℝ} (h : HasDerivAt ψ s p.1) (v : State) :
    fderiv ℝ (slide ψ) p v = (v.1,v.2.1+s*v.1,v.2.2) := by
  have hh := h.comp_hasFDerivAt p px.hasFDerivAt
  have he : HasFDerivAt (slide ψ) (px.prod ((py+s • px).prod pz)) p :=
    px.hasFDerivAt.prodMk ((py.hasFDerivAt.add hh).prodMk pz.hasFDerivAt)
  rw [he.fderiv]
  rfl

theorem slide_tangent (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0)
    (hd : HasDerivAt ψ 0 0) : Affine.Flow.Tangent (slide ψ) := by
  have h : AnalyticAt ℝ (slide ψ) 0 :=
    (px.analyticAt _).prod (((py.analyticAt _).add (AnalyticAt.comp (f := ⇑px) (x := (0:State)) ha (px.analyticAt _))).prod (pz.analyticAt _))
  refine ⟨by simp [slide,hz],h,?_⟩
  have he : fderiv ℝ (slide ψ) 0 = ContinuousLinearMap.id ℝ State := by
    apply ContinuousLinearMap.ext
    intro v
    rw [slide_derivative (p := 0) hd]
    simp
  rw [← he]
  exact h.differentiableAt.hasFDerivAt

theorem Data.slides (D : Data g H ψ k c ν ν₁ β d) :
    Affine.Flow.Tangent (slide ψ) ∧ Affine.Flow.Tangent (slide (-ψ)) := by
  have hd : HasDerivAt ψ 0 0 := by simpa only [D.origin.2.1] using D.curve.differentiableAt.hasDerivAt
  exact ⟨slide_tangent D.curve D.origin.1 hd,
    slide_tangent D.curve.neg (by simp [D.origin.1]) (by simpa using hd.neg)⟩


theorem Data.center_smooth (D : Data g H ψ k c ν ν₁ β d)
    (h : ∀ j, AnalyticAt ℝ (M j) 0) (j : Bool) :
    AnalyticAt ℝ (centered M ψ j) 0 := by
  have ha : AnalyticAt ℝ (M j ∘ slide ψ) 0 :=
    AnalyticAt.comp (by rw [D.slides.1.zero]; exact h j) D.slides.1.analytic
  have hb : AnalyticAt ℝ (deriv ψ ∘ px) 0 :=
    AnalyticAt.comp (f := ⇑px) D.curve.deriv (px.analyticAt 0)
  have hx := (px.analyticAt _).comp ha
  exact hx.prod ((((py.analyticAt _).comp ha).sub (hb.mul hx)).prod ((pz.analyticAt _).comp ha))

theorem Data.center_push (D : Data g H ψ k c ν ν₁ β d) (M : Pair) :
    ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ (slide (-ψ)) p (M j p) =
      centered M ψ j (slide (-ψ) p) := by
  have ht : Tendsto (fun p : State => p.1) (𝓝 (0:State)) (𝓝 0) :=
    (px.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually D.curve.eventually_analyticAt] with p hp
  intro j
  rw [slide_derivative hp.differentiableAt.hasDerivAt.neg,centered,slide_left]
  simp [slide,sub_eq_add_neg]

theorem Data.center_pull (D : Data g H ψ k c ν ν₁ β d) (M : Pair) :
    ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ (slide ψ) p (centered M ψ j p) =
      M j (slide ψ p) := by
  have ht : Tendsto (fun p : State => p.1) (𝓝 (0:State)) (𝓝 0) :=
    (px.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually D.curve.eventually_analyticAt] with p hp
  intro j
  rw [slide_derivative hp.differentiableAt.hasDerivAt,centered]
  simp


theorem Normal.forward (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ q in 𝓝 (0:State), ∀ j, fderiv ℝ (slide (-ψ) ∘ φ) q (F j q) =
      (ω ∘ slide ψ) ((slide (-ψ) ∘ φ) q) • centered M ψ j ((slide (-ψ) ∘ φ) q) := by
  have hs := D.slides
  filter_upwards [N.out.analytic.eventually_analyticAt,N.push,
    N.out.tends.eventually hs.2.analytic.eventually_analyticAt,
    N.out.tends.eventually (D.center_push M)] with p hp hf' ha he
  intro j
  rw [fderiv_comp p ha.differentiableAt hp.differentiableAt,ContinuousLinearMap.comp_apply,
    hf' j,map_smul,he j]
  simp

theorem Normal.backward (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ q in 𝓝 (0:State), ∀ j, fderiv ℝ (ξ ∘ slide ψ) q
      ((ω ∘ slide ψ) q • centered M ψ j q) = F j ((ξ ∘ slide ψ) q) := by
  have hs := D.slides
  filter_upwards [hs.1.analytic.eventually_analyticAt,hs.1.tends.eventually N.pull,
    hs.1.tends.eventually N.back.analytic.eventually_analyticAt,D.center_pull M] with p hp hr ha he
  intro j
  rw [fderiv_comp p ha.differentiableAt hp.differentiableAt,ContinuousLinearMap.comp_apply,
    map_smul,he j]
  exact hr j


theorem Normal.chart (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) (hf : ∀ j, AnalyticAt ℝ (F j) 0) :
    ∃ C : Chart F (centered M ψ), Two.Tangent C.out ∧
      C.out =ᶠ[𝓝 (0:State)] (slide (-ψ) ∘ φ) ∧
      C.back =ᶠ[𝓝 (0:State)] (ξ ∘ slide ψ) := by
  have hs := D.slides
  have hc : AnalyticAt ℝ (ω ∘ slide ψ) 0 :=
    AnalyticAt.comp (by rw [hs.1.zero]; exact N.clock) hs.1.analytic
  refine make_chart hf (D.center_smooth N.smooth) (hs.2.seq N.out)
    (N.back.seq hs.1) ?_ ?_ hc (by simp [hs.1.zero,N.unit]) (N.forward D) (N.backward D)
  · filter_upwards [N.axis] with z hz
    simp [hz.1,slide,D.origin.1]
  filter_upwards [hs.1.tends.eventually N.right] with p hp
  simp [hp]

theorem center_act (M : Pair) (ψ : ℝ → ℝ) (u : ℝ) (p : State) :
    act (centered M ψ) u p =
      let v := act M u (slide ψ p)
      (v.1,v.2.1-deriv ψ p.1*v.1,v.2.2) := by
  ext <;> simp [act,centered]
  ring

theorem Normal.center_rates (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ a b : State → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧
    ∀ᶠ p in 𝓝 (0:State), ∀ u, act (centered M ψ) u p =
      (u,wt u*(g p.1 (ψ p.1+p.2.1)+a p*p.2.2)-deriv ψ p.1*u,
         wt u*(H p.1 (ψ p.1+p.2.1)+b p*p.2.2)) := by
  obtain ⟨a,b,ha,hb,he⟩ := N.rates
  have hs := D.slides.1
  refine ⟨a ∘ slide ψ,b ∘ slide ψ,
    AnalyticAt.comp (by rw [hs.zero]; exact ha) hs.analytic,
    AnalyticAt.comp (by rw [hs.zero]; exact hb) hs.analytic,?_⟩
  filter_upwards [hs.tends.eventually he] with p hp
  intro u
  rw [center_act,hp u]
  simp [slide,add_comm p.2.1]

theorem Normal.plane_rates (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ q in 𝓝 (0:Plane), ∀ u, act (centered M ψ) u (q.1,q.2,0) =
      (u,wt u*g q.1 (ψ q.1+q.2)-deriv ψ q.1*u,wt u*H q.1 (ψ q.1+q.2)) := by
  obtain ⟨a,b,_,_,he⟩ := N.center_rates D
  have ht : Tendsto (fun q : Plane => (q.1,q.2,(0:ℝ))) (𝓝 (0:Plane)) (𝓝 (0:State)) :=
    (lift_analytic 0).continuousAt.tendsto
  filter_upwards [ht.eventually he] with p hp
  intro u
  simpa using hp u

end Switching.Two.Paper
