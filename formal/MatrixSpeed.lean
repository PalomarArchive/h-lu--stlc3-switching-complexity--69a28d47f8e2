import MatrixScale

/-! Removal of the common zero in g(x,ψ(x))/ψ'(x). The numerator
and denominator need not be polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {A B : Plane → ℝ} {r η l : ℝ} {p : Plane} {u v : ℝ → ℝ}

variable {a b c d ν ν₁ : ℝ}

def cancelRatio (u v : ℝ → ℝ) (x : ℝ) := dslope u 0 x / dslope v 0 x

theorem drop_zero (h : Expansion 0 id 3 u (fun x => a*x+b*x^2)) :
    Expansion 0 id 2 (dslope u 0) (fun x => a+b*x) := by
  have ha := h.analytic (by fun_prop)
  have hz : u 0 = 0 := by simpa using h.value rfl (by decide)
  obtain ⟨w,hw,he⟩ := h
  have hq : AnalyticAt ℝ (fun x : ℝ => a+b*x+x^2*w x) 0 := by fun_prop
  refine ⟨w,hw,cancel_punctured ha.choose_spec.dslope_fslope.continuousAt hq.continuousAt ?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with x hx hh
  apply mul_left_cancel₀ (show x ≠ 0 from hx)
  have hd : x*dslope u 0 x = u x := by simpa [hz] using sub_smul_dslope u 0 x
  rw [hd,hh,id_eq]
  ring

structure Speed (u v : ℝ → ℝ) (ν ν₁ : ℝ) : Prop where
  analytic : AnalyticAt ℝ (cancelRatio u v) 0
  expansion : Expansion 0 id 2 (cancelRatio u v) (fun x => ν+ν₁*x)
  at_zero : cancelRatio u v 0 = ν
  derivative : HasDerivAt (cancelRatio u v) ν₁ 0
  equation : ∀ᶠ x in 𝓝 (0:ℝ), u x = cancelRatio u v x * v x
  removable : ∀ᶠ x in 𝓝[≠] (0:ℝ), v x ≠ 0 ∧ cancelRatio u v x = u x / v x

theorem speed_of_jet (hu : Expansion 0 id 3 u (fun x => a*x+b*x^2))
    (hv : Expansion 0 id 3 v (fun x => c*x+d*x^2))
    (hc : c ≠ 0) (h₁ : a = ν*c) (h₂ : b = ν*d+ν₁*c) :
    Speed u v ν ν₁ := by
  have hu₀ : u 0 = 0 := by simpa using hu.value rfl (by decide)
  have hv₀ : v 0 = 0 := by simpa using hv.value rfl (by decide)
  have hq := drop_zero hv
  have hq₀ : dslope v 0 0 = c := by simpa using hq.value rfl (by decide)
  have ha := hq.analytic (by fun_prop)
  have hz := hq₀.trans_ne hc
  have he := ha.continuousAt.eventually_ne hz
  obtain ⟨g,hg,hu'⟩ := drop_zero hu
  obtain ⟨j,hj,hv'⟩ := hq
  have h : Expansion 0 id 2 (cancelRatio u v) (fun x => ν+ν₁*x) := by
    refine ⟨fun x => (g x-ν₁*d-(ν+ν₁*x)*j x)/dslope v 0 x,
      AnalyticAt.div (f := fun x => g x-ν₁*d-(ν+ν₁*x)*j x) (by fun_prop) ha hz,?_⟩
    filter_upwards [he,hu',hv'] with x hx hx' hx''
    unfold cancelRatio
    simp only [id_eq] at hx' hx'' ⊢
    field_simp
    rw [hx',hx'',h₁,h₂]
    ring
  have h₀ := h.analytic (by fun_prop)
  have hd := Expansion.differentiate (n := 1) h (by fun_prop)
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), u x = cancelRatio u v x * v x := by
    filter_upwards [he] with x hx
    have h₃ : x*dslope u 0 x = u x := by simpa [hu₀] using sub_smul_dslope u 0 x
    have h₄ : x*dslope v 0 x = v x := by simpa [hv₀] using sub_smul_dslope v 0 x
    rw [← h₃,cancelRatio,← h₄]
    field_simp
  refine ⟨h₀,h,by simpa using h.value rfl (by decide),?_,hh,?_⟩
  · have h₃ : deriv (cancelRatio u v) 0 = ν₁ := by
      rw [hd.value rfl (by decide)]
      simp
    rw [← h₃]
    exact h₀.differentiableAt.hasDerivAt
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    hh.filter_mono nhdsWithin_le_nhds] with x hx hh₁ hh₂
  have h₄ : x*dslope v 0 x = v x := by simpa [hv₀] using sub_smul_dslope v 0 x
  have hn := h₄.symm.trans_ne (mul_ne_zero (show x ≠ 0 from hx) hh₁)
  exact ⟨hn,(eq_div_iff hn).mpr hh₂.symm⟩

theorem speed_values : Speed gh (deriv ψ) (2/3) (-17/3) :=
  speed_of_jet g_expansion ψ_deriv (by norm_num) (by norm_num) (by norm_num)

end Switching.Two.Affine.Flow
