module
public import MCSSStatementBase

public import SharpNear

@[expose] public section

/-! Complete per-leg estimate with a small additive error. The moment
of a discarded leg is paid for by the original duration. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


namespace Leg
variable (v : Leg F u a b)
def kept (i : Kind) (L ε : ℝ) :=
  max 0 (wt u*v.integral (lowMoment i L)-ε*v.h)

theorem kept_nonneg (i : Kind) (L ε : ℝ) : 0 ≤ v.kept i L ε := le_max_left _ _
theorem kept_ge (i : Kind) (L ε : ℝ) :
    wt u*v.integral (lowMoment i L)-ε*v.h ≤ v.kept i L ε := le_max_right _ _
theorem en_nonneg : 0 ≤ v.integral errSq := v.integral_nonneg (fun _ _ => sq_nonneg _)
theorem rad_nonneg : 0 ≤ v.rad := le_max_of_le_left (abs_nonneg _)
end Leg

namespace ShortLeg
variable {v : Leg F u a b}

theorem mass_bound (hv : ShortLeg J L v) (i : Kind) (hL : 0 < L) :
    wt u*v.integral (lowMoment i L) ≤ wt u*v.h*(v.rad/L)^i.α := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (wt_mem hv.pc).1
  exact v.integral_le (cont_low _ _) (hv.all.imp (fun q hq =>
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hq hL.le) i.αpos.le))

theorem kept_zero (hv : ShortLeg J L v) (i : Kind) (hL : 0 < L)
    (he : δ^i.α ≤ ε) (hr : v.rad ≤ δ*L) : v.kept i L ε = 0 := by
  have h₁ : (v.rad/L)^i.α ≤ ε := (Real.rpow_le_rpow
    (div_nonneg v.rad_nonneg hL.le) ((div_le_iff₀ hL).mpr hr) i.αpos.le).trans he
  have h₂ := mul_le_of_le_one_left v.pos.le (wt_mem hv.pc).2
  have h₃ := mul_le_mul h₂ h₁ (Real.rpow_nonneg (div_nonneg v.rad_nonneg hL.le) _) v.pos.le
  apply max_eq_left
  linarith only [h₃,hv.mass_bound i hL]

theorem kept_power (hv : ShortLeg J L v) (i : Kind) (hL : 0 < L) (he : 0 < ε) :
    L^2*(v.kept i L ε)^i.j ≤ v.rad^2*(wt u*v.h)^i.j := by
  have hp := (wt_mem hv.pc).1
  have hn := div_nonneg v.rad_nonneg hL.le
  have hh := v.pos
  have ht : v.kept i L ε ≤ wt u*v.h*(v.rad/L)^i.α :=
    max_le (mul_nonneg (mul_nonneg hp hh.le) (Real.rpow_nonneg hn _))
      ((sub_le_self _ (mul_pos he hh).le).trans (hv.mass_bound i hL))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.kept_nonneg i L ε) ht i.j)
    (sq_nonneg L)).trans
  rw [mul_pow,i.moment_pow hn,div_pow]
  exact le_of_eq (by field_simp)
end ShortLeg

namespace Jet
variable (A : Jet J)

theorem weighted_cost (i : Kind) (hδ : 0 < δ) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b},
      ShortLeg J L v → i.allows u → δ*L ≤ v.rad → L^k ≤ v.h →
      (1-ε)*A.K i*(v.rad^2*(wt u*v.h)^i.j) ≤ A.β*(wt u*v.integral errSq) := by
  have hβ := A.βpos
  filter_upwards [ShortLeg.endpoint J hδ he he',A.interval_cost hδ he]
    with L hl hl' u a b v hv hu hr hh
  cases i with
  | ends =>
    rcases (show End u from hu) with rfl|rfl
    · norm_num [Kind.j,Kind.power,wt]
    · have h := mul_le_mul_of_nonneg_left (hl hv hr) hβ.le
      norm_num only [Kind.j,Kind.power,wt,K]
      norm_num
      linarith only [h]
  | interval =>
    have h := mul_le_mul_of_nonneg_left (hl' hv hr hh) (mul_nonneg hβ.le (wt_mem hv.pc).1)
    change (1-ε)*(A.β*A.k₂^2/720)*(v.rad^2*(wt u*v.h)^5) ≤ _
    linarith only [h]

theorem short_cost (i : Kind) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b},
      ShortLeg J L v → v.h ≤ L^k →
      (1-ε)*A.K i*(v.rad^2*(wt u*v.h)^i.j) ≤ ε*v.h*L^(2*k) := by
  have hK := A.Kpos i
  filter_upwards [small_pos,small_lt one_pos,
    small_power (A.K i*J.cap^2) he (by decide : 0 < 2)] with L hL h₁ hs u a b v hv hh
  have hw := (wt_mem hv.pc).1
  have hp := v.pos
  have h₂ := mul_le_of_le_one_left hp.le (wt_mem hv.pc).2
  have h₃ : (wt u*v.h)^i.power ≤ L^(2*k) := by
    rw [mul_comm 2 k, pow_mul]
    apply (pow_le_pow_left₀ (mul_nonneg hw hp.le) (h₂.trans hh) i.power).trans
    exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hL.le h₁.le)
      (by rcases i.exp with h|h <;> omega)
  rw [Kind.j,pow_succ (wt u*v.h)]
  apply le_trans (b := 1*A.K i*((J.cap*L)^2*(L^(2*k)*v.h)))
  · have hr := hv.rad
    have hr' := v.rad_nonneg
    have hc := J.cap_pos
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 1-ε ≤ 1) hK.le) (by positivity)).trans
    gcongr
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ v.h*L^(2*k) by positivity)]

theorem leg_cost (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b}, ShortLeg J L v →
      i.allows u →
      (1-ε)*A.K i*L^2*(v.kept i L ε)^i.j ≤ A.β*(wt u*v.integral errSq)+ε*v.h*L^(2*k) := by
  let δ := ε^i.α⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hα : δ^i.α = ε := Real.rpow_inv_rpow he.le i.αpos.ne'
  filter_upwards [small_pos,A.weighted_cost i hδ he he',A.short_cost i he]
    with L hL hl hs u a b v hv hu
  have hp := v.pos
  have hn := mul_nonneg A.βpos.le (mul_nonneg (wt_mem hv.pc).1 v.en_nonneg)
  rcases le_total v.rad (δ*L) with hr|hr
  · rw [hv.kept_zero i hL hα.le hr,zero_pow (by unfold Kind.j; omega),mul_zero]
    exact add_nonneg hn (by positivity)
  rw [mul_assoc ((1-ε)*A.K i)]
  apply (mul_le_mul_of_nonneg_left (hv.kept_power i hL he)
    (mul_nonneg (sub_nonneg.mpr he'.le) (A.Kpos i).le)).trans
  rcases le_total (L^k) v.h with hh|hh
  · exact le_add_of_le_of_nonneg (hl hv hu hr hh) (by positivity)
  · exact le_add_of_nonneg_of_le hn (hs hv hh)
end Jet

end Switching.Two
