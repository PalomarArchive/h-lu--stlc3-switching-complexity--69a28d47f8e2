module
public import MCSSStatementBase

public import AttainPCRun

@[expose] public section

/-! Opposite sides of the amplitude band drive the transverse endpoint
past either admissible target. The midpoint bound works on both half axes. -/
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


variable {τ : ℝ}

theorem abs_times_one (hs : |σ| = 1) (x : ℝ) : |σ*x| = |x| := by rw [abs_mul,hs,one_mul]

theorem Cell.signed_drive (J : Shape F k) (hc : Cell R d x) (hr : R ≤ J.r)
    (hb : 0 < B) (ht : |τ| = 1) (hu : τ*(J.v x-u) = band B*d)
    (hy : y ∈ Icc x (x+d)) (hs : 0 ≤ σ*y) :
    (band B-10)*d*σ*y ≤ σ*τ*J.forcing u y := by
  have hv := hc.slope J hr hy
  have hv' : |τ*(J.v y-J.v x)| ≤ 10*d := by rw [abs_times_one ht]; exact hv
  have h₁ : (band B-10)*d ≤ τ*(J.v y-u) := by
    linarith only [hu,(abs_le.mp hv').1]
  have h₂ := (J.localB y ((hc.inside hy).1.trans (hc.radius.trans hr))).2.1
  have h₃ : 0 ≤ (band B-10)*d := mul_nonneg
    (by unfold band; linarith) hc.step.le
  have h₄ := le_mul_of_one_le_left (h₃.trans h₁) h₂
  unfold Shape.forcing
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₄) hs]

theorem Leg.signed_step (p : Leg F u a b) (h : Speed u) (hp : p.h = duration u d)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) (hc : Cell R d a.1) (hr : R ≤ J.r)
    (hb : 0 < B) (ht : |τ| = 1) (hu : τ*(J.v a.1-u) = band B*d)
    (hσ : |σ| = 1) (hm : extent a.1 d/2 ≤ σ*(a.1+d/2))
    (hy : ∀ y ∈ Icc a.1 (a.1+d), 0 ≤ σ*y)
    (hg : p.On (fun q => |(act F u q).2.1-J.forcing u q.1| ≤ extent a.1 d*d))
    (ha : |a.2.1| ≤ B*extent a.1 d*d^2) (hz : |z| ≤ B*extent a.1 d*d^2) :
    0 ≤ σ*τ*(b.2.1-z) := by
  have hd := hc.step
  have hq := hc.positive
  have hστ : |σ*τ| = 1 := by rw [abs_mul,ht,hσ,one_mul]
  have h₁ : p.On (fun q => (band B-10)*d*σ*q.1-extent a.1 d*d ≤
      σ*τ*(act F u q).2.1) := by
    intro t h₀
    have hi := p.rises h hp hs _ h₀
    have h₁ := hc.signed_drive J hr hb ht hu hi (hy _ hi)
    have h₂ := hg t h₀
    dsimp only at h₂
    rw [← abs_times_one hστ] at h₂
    linarith only [h₁,(abs_le.mp h₂).1]
  have hf := J.ray_end h.pc hs
  rw [hp,h.move] at hf
  have h₂ := Leg.mean_sign h.pc hs h₁
  rw [hf,show (a.1+(a.1+d))/2 = a.1+d/2 by ring] at h₂
  have h₃ : 2*B*extent a.1 d*d ≤ (band B-10)*d*σ*(a.1+d/2)-extent a.1 d*d := by
    have hx := mul_le_mul_of_nonneg_left hm (mul_pos
      (show 0 < band B-10 by unfold band; linarith) hd).le
    unfold band at *
    linarith only [hx,mul_pos hq hd,show 0 < B*extent a.1 d*d by positivity]
  have h₄ := (mul_le_mul h₃ ((h.time hd).1.le.trans_eq hp.symm) hd.le
    (le_trans (by positivity) h₃)).trans h₂
  rw [← abs_times_one hστ] at ha hz
  linarith only [h₄,(abs_le.mp ha).1,(abs_le.mp hz).2]

end Switching.Two
