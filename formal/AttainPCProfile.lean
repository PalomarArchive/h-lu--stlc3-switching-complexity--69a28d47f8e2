module
public import MCSSStatementBase

public import AttainQuadratic

@[expose] public section

/-! Uniform approximation by the centered quadratic on interior cells.
Only two endpoint cells in each constant-density block may be exceptional. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


namespace Grid
theorem scaled (i : Kind) (hk : 4 ≤ k) (H : ℝ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ}, Grid i k H R d → D*d ≤ ε*R := by
  filter_upwards [tiny i hk H (div_pos he hD)] with R h d hg
  have h₁ := mul_le_mul_of_nonneg_left (h hg) hD.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hD.ne'] at h₁
end Grid

namespace Jet
variable (A : Jet J)

theorem pc_derivative (H : ℝ) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a b : State} {d u : ℝ} (p : Leg F u a b),
      Trial .interval k H B R d a → Speed u → |J.v a.1-u| ≤ band B*d →
      p.h = duration u d → p.On (TrialBound J .interval H B (straightCap B) R d a) →
      ∀ t ∈ Icc 0 p.h, |(act F u (p.g t)).2.1-J.forcing u a.1-A.k₂*(wt u)^2*a.1*t| ≤
        9*ε*R*d := by
  obtain ⟨ζ,hζ,hx⟩ := A.drive_linear one_pos he
  filter_upwards [small_pos,hx,Grid.scaled .interval J.order H (band_pos hB) hζ,
    Grid.scaled .interval J.order H (show (0:ℝ)<8 by norm_num) hζ,
    TrialBound.residual J .interval H hB (straight_pos hB) he]
    with R hR hx hv ht hh a b d u p ha hu h₀ hp hq t hs
  have hd := ha.grid.pos
  have hl := hs.2.trans (hp.le.trans (hu.time hd).2)
  have hm : p.On (fun q => ‖q‖ ≤ J.r) := hq.imp (fun _ h => h.safe)
  have hy := (ha.cell.inside (p.rises hu hp hm _ hs)).1.trans ha.cell.radius
  have ht' : |t| ≤ ζ*R := by rw [abs_of_nonneg hs.1]; exact hl.trans (ht ha.grid)
  have h₁ := hx _ _ _ _ hu.pc (by simpa only [one_mul] using hy)
    (by simpa only [one_mul] using ha.cell.low) (h₀.trans (hv ha.grid)) ht'
    (by rw [J.ray hu.pc hm hs,add_sub_cancel_left])
  rw [abs_of_nonneg hs.1,abs_le] at h₁
  have h₂ := hh ha (hq _ hs) hu.pc
  norm_num [Kind.degree,abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl (mul_pos he hR).le,
    mul_le_mul_of_nonneg_left ha.cell.radius (mul_pos he hd).le]

theorem pc_profile (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a b : State} {d u : ℝ} (p : Leg F u a b),
      Trial .interval k H A.offsetCap R d a → Speed u → |J.v a.1-u| ≤ band A.offsetCap*d →
      p.h = duration u d → a.2.1 = A.offset a.1 d → b.2.1 = A.offset (a.1+d) d →
      p.On (TrialBound J .interval H A.offsetCap (straightCap A.offsetCap) R d a) →
      ∀ t ∈ Icc 0 p.h,
        |(p.g t).2.1-Profile.quadratic (A.k₂*(wt u)^2*a.1) p.h t| ≤ ε*R*d^2 := by
  have hb := A.offset_pos
  have hk := abs_pos.mpr A.k₂nz
  obtain ⟨δ,hδ,_,hv⟩ := J.near_speed (div_pos he hk) .interval
  filter_upwards [small_pos,small_lt J.pos,small_mul (band A.offsetCap+10) hδ,
    Grid.scaled .interval J.order H hb (show 0 < ε/8 by positivity),
    A.pc_derivative H hb (show 0 < ε/256 by positivity)]
    with R hR hr hl hw hg a b d u p ha hu hx hp ha₀ hb₀ hq t ht
  have hd := ha.grid.pos
  have h₁ : |a.2.1-A.k₂*(wt u)^2*a.1*p.h^2/12| ≤ ε/8*R*d^2 := by
    have hclose := (ha.cell.close J hr.le hb hx).trans hl.le
    have h₁ := A.offset_start (d := d) ha.cell.low (hv _ hclose).2.2.2.1
    rw [mul_div_cancel₀ _ hk.ne'] at h₁
    rw [ha₀,hp]
    linarith only [h₁,show 0 < ε*R*d^2 by positivity]
  have h₂ : |b.2.1-a.2.1| ≤ ε/8*R*d^2 := by
    rw [ha₀,hb₀,A.offset_delta,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
        (hw ha.grid)) (sq_nonneg _)
  have h₃ := p.center_quadratic (by positivity) (hg p ha hu hx hp hq) h₁ h₂ t ht
  have h₄ := hp.le.trans (hu.time hd).2
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (show 0 < ε*R*d by positivity).le,
    show 0 < ε*R*d^2 by positivity]
end Jet

end Switching.Two
