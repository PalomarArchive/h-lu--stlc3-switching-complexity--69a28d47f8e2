module

public import AuxSeed.LiveCount
public import AuxSeed.SharpDrive

@[expose] public section

/-! An uncoupled scalar comparison equation. The third component is
irrelevant to this estimate. It is enough that the absolute transverse
error in the forcing be bounded by a constant times |e|. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}


def Flat (J : Shape F k) : Prop :=
  ∀ u, PC u → ∀ q, ‖q‖ ≤ J.r → |(act F u q).2.1-J.forcing u q.1| ≤ J.M*|q.2.1|

namespace Flat
variable (hf : Flat J)
include hf

theorem window {p : Leg F u a b} (hu : PC u) (hs : p.On (fun q => ‖q‖ ≤ J.r))
    (ht : J.M*p.h ≤ 1) (hp : 0 < u) (hx : l = u*p.h)
    (hl : l ≤ L) (hl' : L ≤ 1) (hg : L = l ∨ u = 1) :
    p.rad^2*L^2*l^3 ≤ 10^33*(wt u*p.integral errSq) := by
  have hm := J.Mpos
  have hR := p.rad_nonneg
  have hd : 0 < l := hx.symm ▸ mul_pos hp p.pos
  have hL := hd.trans_le hl
  have hlen : l ≤ p.h := by rw [hx]; exact mul_le_of_le_one_left p.pos.le hu.2
  have hr : l ≤ 2*p.rad := by
    have ha : |a.1| ≤ p.rad := le_max_left _ _
    have hb : |b.1| ≤ p.rad := le_max_right _ _
    linarith only [ha,hb,le_abs_self b.1,neg_le_abs a.1,J.ray_end hu hs,hx]
  obtain ⟨s,h₀,h₁,h₂,h₃⟩ := J.band_center hu hs hx hp hl' hg
  let σ := orient (p.g s).1*orient (J.v (p.g s).1-u)
  have hσ : |σ| = 1 := by simp [σ,abs_mul]
  have h₄ : 0 < l/1000000 := by positivity
  let q := p.part h₀ h₄ h₁
  have hq : q.h = l/1000000 := rfl
  have hsmall : J.M*q.h ≤ 1/100 := by
    rw [hq]; linarith only [ht,mul_le_mul_of_nonneg_left hlen hm.le]
  have he (t : ℝ) (h : t ∈ Ioo 0 q.h) :
      p.rad*L/1000000-J.M*|(q.g t).2.1| ≤ σ*(act F u (q.g t)).2.1 := by
    rw [hq] at h
    have ht' : s+t ∈ Ioo s (s+l/1000000) := ⟨by linarith [h.1],by linarith [h.2]⟩
    have hx' := J.band_sign hu hs hp hl hr h₀ h₁ h₂ h₃ ht'
    have hb : |(act F u (q.g t)).2.1-J.forcing u (q.g t).1| ≤ J.M*|(q.g t).2.1| :=
      hf _ hu _ (hs _ (Icc_subset_Icc h₀ h₁ (Ioo_subset_Icc_self ht')))
    have hg' := neg_le_abs (σ*((act F u (q.g t)).2.1-J.forcing u (q.g t).1))
    rw [abs_mul,hσ,one_mul,mul_sub] at hg'
    change p.rad*L/1000000 ≤ σ*J.forcing u (q.g t).1 at hx'
    linarith only [hb,hg',hx']
  have h₅ := (q.soft_linear hσ (by positivity) hm.le hsmall he).trans
    (p.part_energy h₀ h₄ h₁)
  rw [hq] at h₅
  have h₆ : 1/2 ≤ wt u := by unfold wt; linarith
  linarith only [h₅,mul_le_mul_of_nonneg_right h₆ p.en_nonneg,p.en_nonneg]

theorem rising (i : Kind) {p : Leg F u a b} (hu : i.allows u)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) (ht : J.M*p.h ≤ 1) (ht' : p.h ≤ 1) (hp : 0 < u) :
    p.rad^2*(b.1-a.1)^i.j ≤ 10^33*(wt u*p.integral errSq) := by
  have hpc := i.pc hu
  have hℓ : b.1-a.1 = u*p.h := by linarith [J.ray_end hpc hs]
  have hl : b.1-a.1 ≤ 1 := by rw [hℓ]; exact (mul_le_of_le_one_left p.pos.le hpc.2).trans ht'
  cases i with
  | ends =>
    have hg : u = 1 := by rcases (show End u from hu) with h|h <;> linarith
    simpa only [Kind.j,Kind.power,one_pow,mul_one] using
      hf.window hpc hs ht hp hℓ hl le_rfl (Or.inr hg)
  | interval =>
    have h := hf.window hpc hs ht hp hℓ le_rfl hl (Or.inl rfl)
    rw [mul_assoc,← pow_add] at h
    exact h
end Flat

end ProofSeedSwitching.Two
