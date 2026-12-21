module
public import MCSSStatementBase

public import SharpProjection

@[expose] public section

/-! Nonnegative tests on the range of the square root. Truncation near
zero yields everywhere differentiable primitives and a uniform error. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


structure MomentTest (f g : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  nonneg : ∀ R x : ℝ, x ∈ Icc 0 R → 0 ≤ f R x
  primitive : ∀ R, Continuous (g R)
  zero : ∀ R, g R 0 = 0
  deriv : ∀ R x : ℝ, 0 < x → HasDerivAt (g R) (f R x) x

def cutoff (f : ℝ → ℝ → ℝ) (δ R y : ℝ) :=
  f R (Real.sqrt y)/(2*max δ (Real.sqrt y))
def regular (f : ℝ → ℝ → ℝ) (δ R y : ℝ) := ∫ t in (0:ℝ)..y, cutoff f δ R t

namespace MomentTest
variable {f g : ℝ → ℝ → ℝ} (D : MomentTest f g)
include D

theorem cont_f (R : ℝ) : Continuous (f R) :=
  D.cont.comp (continuous_const.prodMk continuous_id)

theorem bound (H : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ R ∈ Icc 0 H, ∀ x ∈ Icc 0 H, |f R x| ≤ M := by
  obtain ⟨M,hM,hb⟩ := compact_bound ((isCompact_Icc (a := (0:ℝ)) (b := H)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := H))) D.cont.continuousOn
  exact ⟨M,hM,fun R hr x hx => hb (R,x) ⟨hr,hx⟩⟩

theorem diff (hd : 0 < δ) (R y : ℝ) :
    HasDerivAt (regular f δ R) (cutoff f δ R y) y := by
  have h : Continuous (cutoff f δ R) :=
    ((D.cont_f R).comp Real.continuous_sqrt).div
      (continuous_const.mul (continuous_const.max Real.continuous_sqrt))
      (fun _ => by dsimp; positivity)
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem increasing (hd : 0 < δ) (hR : 0 ≤ R) :
    MonotoneOn (regular f δ R) (Icc 0 (R^2)) := by
  have hc := continuous_iff_continuousAt.mpr (fun y => (D.diff hd R y).continuousAt)
  intro x hx y hy h
  have h₁ := mvtLower h hc.continuousOn (d := cutoff f δ R) (L := 0)
    (fun t _ => D.diff hd R t) (fun t ht =>
      div_nonneg (D.nonneg _ _ ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt
        (ht.2.le.trans hy.2)).trans (Real.sqrt_sq hR).le⟩) (by positivity))
  linarith

theorem approximate (hd : 0 < δ) (hR : 0 ≤ R)
    (hb : ∀ x ∈ Icc 0 R, f R x ≤ H) :
    g R R ≤ regular f δ R (R^2)+H*δ := by
  let P := fun x : ℝ => regular f δ R (x^2)
  have h0 : P 0 = 0 := by simp [P,regular]
  have hc := continuous_iff_continuousAt.mpr (fun y => (D.diff hd R y).continuousAt)
  have hp : Continuous P := hc.comp (continuous_id.pow 2)
  have hh : 0 ≤ H := (D.nonneg R 0 (left_mem_Icc.mpr hR)).trans (hb 0 (left_mem_Icc.mpr hR))
  have h₁ {x : ℝ} (hx : x ∈ Icc 0 R) : g R x ≤ H*x := by
    have ha := mvtUpper hx.1 (D.primitive R).continuousOn (d := f R)
      (fun t ht => D.deriv R t ht.1) (fun t ht => hb t ⟨ht.1.le,ht.2.le.trans hx.2⟩)
    simpa [D.zero] using ha
  have h₂ {x : ℝ} (hx : x ∈ Icc 0 R) : 0 ≤ P x := by
    rw [← h0]
    exact D.increasing hd hR (by simp; positivity)
      ⟨sq_nonneg _,pow_le_pow_left₀ hx.1 hx.2 2⟩ (by simp; positivity)
  rcases le_total R δ with h|h
  · exact (h₁ (right_mem_Icc.mpr hR)).trans
      (le_add_of_nonneg_of_le (h₂ (right_mem_Icc.mpr hR)) (mul_le_mul_of_nonneg_left h hh))
  have he (x : ℝ) (hx : x ∈ Ioo δ R) : HasDerivAt P (f R x) x := by
    have hx' := hd.trans hx.1
    convert (D.diff hd R (x^2)).comp x ((hasDerivAt_id' x).fun_pow 2) using 1
    · rfl
    simp [cutoff,Real.sqrt_sq hx'.le,max_eq_right hx.1.le]
    field_simp
  have h₃ := mvtUpper h ((D.primitive R).sub hp).continuousOn (d := fun _ => 0)
    (L := 0) (fun x hx => by simpa using (D.deriv R x (hd.trans hx.1)).sub (he _ hx))
    (fun _ _ => le_rfl)
  change g R R ≤ P R+H*δ
  simp only [Pi.sub_apply] at h₃
  linarith only [h₃,h₁ ⟨hd.le,h⟩,h₂ ⟨hd.le,h⟩]

theorem smooth (H : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R ∈ Icc 0 H, g R R ≤ regular f δ R (R^2)+ε := by
  obtain ⟨M,hM,hb⟩ := D.bound H
  have hm : 0 < M := by linarith
  refine ⟨ε/M,by positivity,?_⟩
  intro R hR
  have h := D.approximate (div_pos he hm) hR.1 (H := M)
    (fun x hx => (le_abs_self _).trans (hb _ hR x ⟨hx.1,hx.2.trans hR.2⟩))
  rwa [mul_div_cancel₀ _ hm.ne'] at h
end MomentTest

end Switching.Two
