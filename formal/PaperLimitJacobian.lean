module
public import MCSSStatementBase

public import PaperLimitReturn

@[expose] public section

/-! The horizontal minor in (D,C) and the remaining derivative along (1,2,1). -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}


abbrev jac (κ c β a : ℝ) : State →L[ℝ] State :=
  fderiv ℝ (endpoint κ c β) (symmetric a)

theorem jac_xy (κ c β a : ℝ) (v : State) :
    (jac κ c β a v).1 = v.1-v.2.1+v.2.2 ∧
    (jac κ c β a v).2.1 = κ*a*(2*v.1-v.2.1) := by
  let q := fun t : ℝ => symmetric a + t • v
  have hl : HasDerivAt q v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (symmetric a))
  have hm := (endpoint_analytic κ c β (symmetric a)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp [q])
  have hr := px.hasFDerivAt.comp_hasDerivAt _ hl
  have hs := py.hasFDerivAt.comp_hasDerivAt _ hl
  have ht := pz.hasFDerivAt.comp_hasDerivAt _ hl
  have hu := hr.fun_sub hs
  have hx := hu.fun_add ht
  constructor
  · exact (px.hasFDerivAt.comp_hasDerivAt _ hm).unique
      (hx.congr_of_eventuallyEq (Eventually.of_forall fun t => (endpoint_xy κ c β (q t)).1))
  have hy := ((((hr.fun_pow 2).fun_add (hx.fun_pow 2)).fun_sub (hu.fun_pow 2)).const_mul (κ/2))
  apply (py.hasFDerivAt.comp_hasDerivAt _ hm).unique
  apply HasDerivAt.congr_deriv
    (hy.congr_of_eventuallyEq (Eventually.of_forall fun t => (endpoint_xy κ c β (q t)).2))
  simp [q,symmetric,px,py,pz]
  ring

def minor (κ c β a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := jac κ c β a (0,1,0)
  let y := jac κ c β a (0,0,1)
  !![x.1,y.1;x.2.1,y.2.1]

theorem horizontal_det (κ c β a : ℝ) : (minor κ c β a).det = κ*a := by
  simp [Matrix.det_fin_two,minor,(jac_xy κ c β a _).1,(jac_xy κ c β a _).2]

theorem vertical_deriv (κ c β a : ℝ) :
    (jac κ c β a (1,2,1)).2.2 = 2*β*(c-κ/2)^2*a^4 := by
  have hi := hasDerivAt_id' a
  have hs : HasDerivAt symmetric (1,2,1) a := by
    exact (hi.prodMk ((hi.const_mul 2).prodMk hi)).congr_deriv (by simp)
  have hh := (endpoint_analytic κ c β (symmetric a)).differentiableAt.hasFDerivAt.comp_hasDerivAt a hs
  have hw := ((hi.fun_pow 5).const_mul (2/5*β*(c-κ/2)^2)).const_add (-1)
  apply (pz.hasFDerivAt.comp_hasDerivAt _ hh).unique
  apply HasDerivAt.congr_deriv
    (hw.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg (fun p : State => p.2.2)
      (endpoint_symmetric κ c β t)))
  norm_num
  ring


theorem vertical_pos (hb : 0 < β) (hc : κ/2 < c) (ha : 0 < a) :
    0 < (jac κ c β a (1,2,1)).2.2 := by
  rw [vertical_deriv]
  have h := sub_pos.mpr hc
  positivity

theorem regular (hk : 0 < κ) (hb : 0 < β) (hc : κ/2 < c) (ha : 0 < a) :
    Function.Bijective (jac κ c β a) := by
  have h : (jac κ c β a).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change jac κ c β a v = 0 at hv
    obtain ⟨hx,hy⟩ := jac_xy κ c β a v
    rw [hv] at hx hy
    change (0:ℝ) = _ at hx hy
    have h1 := (mul_eq_zero.mp hy.symm).resolve_left (mul_pos hk ha).ne'
    have he : v = v.1 • ((1,2,1) : State) := by
      ext <;> simp <;> linarith
    rw [he,map_smul] at hv
    have hz : v.1 * (jac κ c β a (1,2,1)).2.2 = 0 := congrArg (fun p : State => p.2.2) hv
    rw [(mul_eq_zero.mp hz).resolve_right (vertical_pos hb hc ha).ne'] at he
    simpa using he
  have h₁ := LinearMap.ker_eq_bot.mp h
  exact ⟨h₁,LinearMap.injective_iff_surjective.mp h₁⟩

theorem open_at (hk : 0 < κ) (hb : 0 < β) (hc : κ/2 < c) (ha : 0 < a) :
    Filter.map (endpoint κ c β) (𝓝 (symmetric a)) =
      𝓝 (endpoint κ c β (symmetric a)) := by
  let A := (LinearEquiv.ofBijective (jac κ c β a).toLinearMap (regular hk hb hc ha)).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt (endpoint κ c β) A.toContinuousLinearMap (symmetric a) :=
    (endpoint_analytic κ c β _).hasStrictFDerivAt
  exact hA.map_nhds_eq_of_equiv

end Blowup

end Switching.Two.Paper
