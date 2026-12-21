module
public import MCSSStatementBase

public import SharpLeg

@[expose] public section

/-! The endpoint case, and the low-speed part of the interval case. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem orient_error {σ C : ℝ} (hσ : |σ| = 1) (h : |x-y| ≤ C) :
    σ*y-C ≤ σ*x := by
  have h₁ := neg_le_abs (σ*(x-y))
  rw [abs_mul,hσ,one_mul] at h₁
  linarith only [h₁,h]

namespace ShortLeg
variable {v : Leg F u a b}

theorem endpoint (J : Shape F k) (hδ : 0 < δ) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b : State} {v : Leg F 1 a b}, ShortLeg J L v →
      δ*L ≤ v.rad →
      (1-ε)*(J.k₁^2*v.rad^2*v.h^3/12) ≤ v.integral errSq := by
  have hk := J.k₁pos
  filter_upwards [small_pos,short_fast J hδ (show 0 < ε*δ/4 by positivity),
    uniform_lead J (show 0 < J.k₁*ε*δ/4 by positivity)] with L hL h h' a b v hv hr
  obtain ⟨s,hs,hs'⟩ := v.anchor
  let σ := -orient (v.g s).1
  have hσ : |σ| = 1 := by simp [σ]
  have hd := h hv hr (by norm_num)
  have hp : 0 ≤ v.rad := (abs_nonneg _).trans hs'.le
  have hA : 0 ≤ (1-ε/2)*J.k₁*v.rad :=
    mul_nonneg (mul_nonneg (by linarith) hk.le) hp
  have ha := v.linear_cost hσ hA (fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    have h₁ := orient_error hσ (h' hv t ht')
    have h₂ := orient_near (v.g s).1 (v.g t).1
    rw [hs'] at h₂
    have h₃ : v.rad-ε*δ/4*L ≤ orient (v.g s).1*(v.g t).1 :=
      le_trans (by linarith only [hv.diam hs ht',hd]) h₂
    have hlead : lead J 1 = -J.k₁ := by unfold lead Shape.k₁; ring
    rw [hlead] at h₁
    unfold σ at *
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ hk.le,
      mul_le_mul_of_nonneg_left hr (mul_pos hk he).le])
  apply le_trans _ ha
  rw [mul_pow,mul_pow]
  have hh := v.pos
  linarith only [show 0 ≤ ε^2*J.k₁^2*v.rad^2*v.h^3 by positivity]

theorem window_rad (hv : ShortLeg J L v) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hr : d*v.h ≤ v.rad/2) :
    ∃ l σ : ℝ, 0 ≤ l ∧ l+d*v.h ≤ v.h ∧ |σ| = 1 ∧
      ∀ t ∈ Icc 0 (d*v.h), v.rad/2 ≤ σ*(v.g (l+t)).1 := by
  have hh := v.pos
  obtain ⟨s,hs,hs'⟩ := v.anchor
  let l := min s (v.h-d*v.h)
  have hl : 0 ≤ l := le_min hs.1 (sub_nonneg.mpr (mul_le_of_le_one_left hh.le hd'))
  have hl' : l+d*v.h ≤ v.h := by linarith only [show l ≤ v.h-d*v.h from min_le_right _ _]
  have hs₁ : l ≤ s := min_le_left _ _
  have hs₂ : s ≤ l+d*v.h := by
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ (by positivity)) (by linarith [hs.2])
  refine ⟨l,orient (v.g s).1,hl,hl',orient_abs _,?_⟩
  intro t ht
  have ht' : l+t ∈ Icc 0 v.h := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd₁ : |l+t-s| ≤ d*v.h := abs_le.mpr
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h₁ := orient_near (v.g s).1 (v.g (l+t)).1
  rw [hs'] at h₁
  linarith only [h₁,(hv.sep hs ht').trans hd₁,hr]

theorem slow (J : Shape F k) (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b},
      ShortLeg J L v → δ*L ≤ v.rad → u ≤ 1/8 →
      B^2*(wt u)^4*v.rad^2*v.h^5/720 ≤ v.integral errSq := by
  let d := min 1 (δ/4)
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₂ : d ≤ δ/4 := min_le_right _ _
  filter_upwards [small_pos,uniform_lead J (show 0 < δ/32 by positivity),
    small_power (4*B^2) (show 0 < d^3/1024 by positivity) (by decide : 0 < 2)]
    with L hL hl hb u a b v hv hr hu
  have hh := v.pos
  have hd' : d*v.h ≤ v.rad/2 := by
    linarith only [hr,mul_le_mul hd₂ hv.duration hh.le (by positivity)]
  obtain ⟨l,σ,h₁,h₂,hσ,hm⟩ := hv.window_rad hd hd₁ hd'
  have hp := mul_pos hd hh
  have hlead : 1/8 ≤ lead J u := by
    have h₃ := J.v₀.1
    exact (show 1/8 ≤ 1*(J.v 0-u) by linarith).trans
      (mul_le_mul_of_nonneg_right J.B₀.1 (by linarith))
  have h₀ : 0 ≤ v.rad := (mul_pos hδ hL).le.trans hr
  have hcost := (v.part h₁ hp h₂).linear_cost hσ
    (show 0 ≤ v.rad/32 by positivity) (fun t ht => by
      have ht' : t ∈ Icc 0 (d*v.h) := Ioo_subset_Icc_self ht
      have ht₁ : l+t ∈ Icc 0 v.h := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
      have h₃ := orient_error hσ (hl hv _ ht₁)
      change v.rad/32 ≤ σ*(act F u (v.g (l+t))).2.1
      linarith only [h₃,mul_le_mul hlead (hm t ht') (by positivity)
        (by linarith : 0 ≤ lead J u),hr])
  have h₃ := hcost.trans (v.part_energy h₁ hp h₂)
  change (v.rad/32)^2*(d*v.h)^3/12 ≤ _ at h₃
  have h₄ : B^2*(wt u)^4*v.h^2 ≤ d^3/1024 := by
    have h₅ := pow_le_one₀ (wt_mem hv.pc).1 (wt_mem hv.pc).2 (n := 4)
    apply le_trans (b := B^2*1*(2*L)^2) (by gcongr; exact hv.duration)
    linarith only [hb]
  apply le_trans _ h₃
  linarith only [mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ v.rad^2*v.h^3 by positivity),show 0 ≤ d^3*v.rad^2*v.h^3 by positivity]
end ShortLeg

end Switching.Two
