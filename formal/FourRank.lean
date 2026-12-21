module
public import MCSSStatementBase

public import FourRegular
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Rank of the signed endpoint map. The first two parameters change
the horizontal endpoint, the third dilates the entire reference path. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C D s a₀ b₀ : ℝ} {F : State → State} {p : State}


def base (s : ℝ) : State := (0,0,s)
abbrev J (F : State → State) (s : ℝ) := fderiv ℝ F (base s)

structure Regular (F : State → State) (s : ℝ) : Prop where
  strict : HasStrictFDerivAt F (J F s) (base s)
  rank : Function.Bijective (J F s)

theorem Regular.open_at (h : Regular F s) :
    Filter.map F (𝓝 (base s)) = 𝓝 (F (base s)) := by
  let e := (LinearEquiv.ofBijective (J F s).toLinearMap h.rank).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F e.toContinuousLinearMap (base s) := h.strict
  exact he.map_nhds_eq_of_equiv

theorem Regular.eventually (h : Regular F s) {P : State → Prop}
    (hp : ∀ᶠ p in 𝓝 (base s), P (F p)) : ∀ᶠ p in 𝓝 (F (base s)), P p := by
  rw [← h.open_at,eventually_map]
  exact hp

theorem Regular.interior (h : Regular F s) {S : Set State}
    (hp : ∀ᶠ p in 𝓝 (base s), F p ∈ S) : F (base s) ∈ interior S :=
  mem_interior_iff_mem_nhds.mpr (h.eventually (P := (· ∈ S)) hp)

theorem horizontal {b : State → ℝ} (hf : DifferentiableAt ℝ F (base s))
    (hb : DifferentiableAt ℝ b (base s))
    (h : ∀ p, (F p).1 = A*p.1+b p*p.2.1 ∧ (F p).2.1 = C*p.1+D*p.2.1) (v : State) :
    (J F s v).1 = A*v.1+b (base s)*v.2.1 ∧ (J F s v).2.1 = C*v.1+D*v.2.1 := by
  let q := fun t : ℝ => base s + t • v
  have hl : HasDerivAt q v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (base s))
  have hz : base s = q 0 := by simp [q]
  have hm := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hz
  have hu := hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hz
  have hx := px.hasFDerivAt.comp_hasDerivAt _ hl
  have hy := py.hasFDerivAt.comp_hasDerivAt _ hl
  constructor
  · apply (px.hasFDerivAt.comp_hasDerivAt _ hm).unique
    apply HasDerivAt.congr_deriv (((hx.const_mul A).fun_add (hu.fun_mul hy)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (h (q t)).1))
    simp [px,py,q,base]
  exact (py.hasFDerivAt.comp_hasDerivAt _ hm).unique
    (((hx.const_mul C).fun_add (hy.const_mul D)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (h (q t)).2))


theorem vertical (hf : DifferentiableAt ℝ F (base s))
    (h : HasDerivAt (fun t => (F (base t)).2.2) r s) :
    (J F s (0,0,1)).2.2 = r := by
  have hz := hasDerivAt_const s (0:ℝ)
  have hh : HasDerivAt base (0,0,1) s := hz.prodMk (hz.prodMk (hasDerivAt_id' s))
  exact (pz.hasFDerivAt.comp_hasDerivAt _ (hf.hasFDerivAt.comp_hasDerivAt s hh)).unique h

theorem bijective
    (hxy : ∀ v, (J F s v).1 = A*v.1+B*v.2.1 ∧ (J F s v).2.1 = C*v.1+D*v.2.1)
    (hdet : A*D-B*C ≠ 0) (hz : (J F s (0,0,1)).2.2 ≠ 0) :
    Function.Bijective (J F s) := by
  have hh : (J F s).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change J F s v = 0 at hv
    obtain ⟨hx,hy⟩ := hxy v
    rw [hv] at hx hy
    change (0:ℝ) = _ at hx hy
    have hx' : (A*D-B*C)*v.1 = 0 := by
      linarith only [congrArg (fun r => D*r) hx,congrArg (fun r => B*r) hy]
    have hy' : (A*D-B*C)*v.2.1 = 0 := by
      linarith only [congrArg (fun r => C*r) hx,congrArg (fun r => A*r) hy]
    have he : v = v.2.2 • ((0,0,1) : State) := by
      ext <;> simp [(mul_eq_zero.mp hx').resolve_left hdet,(mul_eq_zero.mp hy').resolve_left hdet]
    rw [he,map_smul] at hv
    have hz' : v.2.2 * (J F s (0,0,1)).2.2 = 0 := congrArg (fun p : State => p.2.2) hv
    rw [(mul_eq_zero.mp hz').resolve_right hz] at he
    simpa using he
  have h₁ := LinearMap.ker_eq_bot.mp hh
  exact ⟨h₁,LinearMap.injective_iff_surjective.mp h₁⟩

theorem regular {b : State → ℝ} (hf : ContDiff ℝ 1 F)
    (hb : DifferentiableAt ℝ b (base s))
    (h : ∀ p, (F p).1 = A*p.1+b p*p.2.1 ∧ (F p).2.1 = C*p.1+D*p.2.1)
    (hdet : A*D-b (base s)*C ≠ 0)
    (hv : HasDerivAt (fun t => (F (base t)).2.2) r s) (hr : r ≠ 0) :
    Regular F s := by
  have hd := hf.hasStrictFDerivAt (x := base s) (by simp)
  exact ⟨hd,bijective (horizontal hd.differentiableAt hb h) hdet
    ((vertical hd.differentiableAt hv).trans_ne hr)⟩

end Rank

end Switching.Four
