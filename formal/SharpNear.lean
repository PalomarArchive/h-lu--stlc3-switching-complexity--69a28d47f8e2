module
public import MCSSStatementBase

public import SharpFar

@[expose] public section

/-! Correct active weight p⁵ on a fast interval leg. Durations below L^k
are allowed a separately summable error. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

open Profile

namespace Jet
variable (A : Jet J)

theorem near_cost (hδ : 0 < δ) (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0,
      ∀ {u : ℝ} {a b : State} {v : Leg F u a b}, ShortLeg J L v →
      δ*L ≤ v.rad → 1/8 ≤ u → L^k ≤ v.h →
      ∀ s ∈ Icc 0 v.h, |(v.g s).1| = v.rad → |J.v (v.g s).1-u| ≤ ζ*L →
      (1-ε)*(A.k₂^2*(wt u)^4*v.rad^2*v.h^5/720) ≤ v.integral errSq := by
  let θ := ε/2161
  let η := θ*|A.k₂| *δ/8
  have hθ : 0 < θ := by unfold θ; positivity
  have hk := A.k₂nz
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ζ,hζ,hζ'⟩ := A.drive_linear J.cap_pos hη
  have hk' := J.order
  have hm := J.Mpos
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [small_pos,hζ',ShortLeg.short_fast J hδ hζ,small_mul (2*J.M) hθ,
    small_pow (J.M*J.cap) hη (by omega : k+1 < 2*k+1)]
    with L hL hl hs h₀ h₁ u a b v hv hr hu hh s ht hR hgap
  let y := (v.g s).1
  let D := A.k₂*(wt u)^2*y
  let B := J.forcing u y + D*(v.h/2-s)
  have hM : J.M*v.h ≤ θ := by
    linarith only [h₀,mul_le_mul_of_nonneg_left hv.duration hm.le]
  have hσ := hs hv hr hu
  have hp : 1/2 ≤ wt u := by unfold wt; linarith
  have hD : 2*η*L ≤ θ*|D| := by
    unfold D η y
    rw [abs_mul,abs_mul,abs_pow,hR,sq_abs]
    have hp' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hp 2
    have hp'' := mul_le_mul hp' hr (mul_pos hδ hL).le (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hp'' (show 0 ≤ θ*|A.k₂| by positivity)]
  have hc := v.quadratic_cost (A₀ := D) B hθ.le hM (fun t ht' => by
    have ht₀ := Ioo_subset_Icc_self ht'
    have ht₁ : |t-s| ≤ v.h := abs_le.mpr
      ⟨by linarith [ht.2,ht₀.1],by linarith [ht.1,ht₀.2]⟩
    have hq := hv.tube t ht₀
    have h₁' := hl _ _ u (t-s) hv.pc hq.x (hv.tube s ht).x hgap
      (ht₁.trans hσ) (J.change_x hv.pc hv.safe ht ht₀)
    have h₂' : J.M*|(v.g t).2.2| ≤ η*L*v.h := by
      rw [pow_succ L k] at h₁
      linarith only [h₁,mul_le_mul_of_nonneg_left hq.w hm.le,
        mul_le_mul_of_nonneg_left hh (mul_pos hη hL).le]
    have h₃' : (act F u (v.g t)).2.1-linear D v.h t-B =
        ((act F u (v.g t)).2.1-J.forcing u (v.g t).1)+
        (J.forcing u (v.g t).1-J.forcing u (v.g s).1-A.k₂*(wt u)^2*(v.g s).1*(t-s)) := by
      unfold B linear D y; ring
    rw [h₃']
    apply (abs_add_le _ _).trans
    have h₄' : |(act F u (v.g t)).2.1-J.forcing u (v.g t).1| ≤
      J.M*(|(v.g t).2.1|+|(v.g t).2.2|) := J.horiz _ hv.pc _ hq.safe
    linarith only [h₄',h₁',h₂',mul_le_mul_of_nonneg_left ht₁ (mul_pos hη hL).le,
      mul_le_mul_of_nonneg_right hD v.pos.le])
  have hd : D^2 = A.k₂^2*(wt u)^4*v.rad^2 := by
    unfold D y
    rw [mul_pow,mul_pow,← pow_mul,← hR,sq_abs]
  rw [hd] at hc
  apply le_of_mul_le_mul_left _ (show 0 < 1+θ by positivity)
  apply le_trans _ hc
  apply le_of_eq_of_le (mul_assoc _ _ _).symm
  apply mul_le_mul_of_nonneg_right _ (by have := v.pos; positivity)
  unfold θ
  nlinarith only [sq_nonneg ε]

theorem interval_cost (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b},
      ShortLeg J L v → δ*L ≤ v.rad → L^k ≤ v.h →
      (1-ε)*(A.k₂^2*(wt u)^4*v.rad^2*v.h^5/720) ≤ v.integral errSq := by
  obtain ⟨ζ,hζ,h⟩ := A.near_cost hδ he
  filter_upwards [h,ShortLeg.slow J hδ A.k₂,ShortLeg.far J hδ hζ A.k₂]
    with L hn hs hf u a b v hv hr hh
  have hp := v.pos
  have h₀ := mul_le_of_le_one_left
    (show 0 ≤ A.k₂^2*(wt u)^4*v.rad^2*v.h^5/720 by positivity) (show 1-ε ≤ 1 by linarith)
  rcases le_total u (1/8) with hu|hu
  · exact h₀.trans (hs hv hr hu)
  obtain ⟨s,ht,hR⟩ := v.anchor
  rcases le_total |J.v (v.g s).1-u| (ζ*L) with h'|h'
  · exact hn hv hr hu hh s ht hR h'
  · exact h₀.trans (hf hv hr hu s ht hR h')

end Jet

end Switching.Two
