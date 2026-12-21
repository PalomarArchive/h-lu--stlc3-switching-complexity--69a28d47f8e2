module
public import MCSSStatementBase

public import AttainPCSign

@[expose] public section

/-! Exact interpolation of successive transverse data by a single
positive-time leg of a constant convex combination. -/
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


theorem pc_cell (U : Room J) (H : ℝ) (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a : State} {d z : ℝ}, Trial .interval k H B R d a →
      |z| ≤ B*extent a.1 d*d^2 → ∃ (b : State) (u : ℝ) (p : Leg F u a b),
        Speed u ∧ |u-J.v 0| ≤ ε ∧ |J.v a.1-u| ≤ band B*d ∧
        p.h = duration u d ∧ b.1 = a.1+d ∧ b.2.1 = z ∧
        p.On (TrialBound J .interval H B (straightCap B) R d a) := by
  have hD := straight_pos hb
  have hB := band_pos hb
  have hL := U.Lpos
  filter_upwards [small_lt J.pos,small_mul (8*U.L) (show (0:ℝ)<1/2 by norm_num),
    small_mul (band B+10) (show 0 < min ε (1/8) by positivity),
    Trial.fits U .interval H hb,Trial.bounds U .interval H hb hD,
    TrialBound.residual J .interval H hb hD one_pos]
    with R hr hu hv hf hg hh a d z ha hz
  have hd := ha.grid.pos
  have hf := hf ha
  have ht : U.L*(8*d) ≤ 1/2 := by
    linarith only [hu,mul_le_mul_of_nonneg_left ha.cell.width hL.le]
  let l := J.v a.1-band B*d
  let r := J.v a.1+band B*d
  have hlr : l ≤ r := by unfold l r; linarith [mul_pos hB hd]
  have hs {u : ℝ} (h : u ∈ Icc l r) : |J.v a.1-u| ≤ band B*d := by
    obtain ⟨h₁,h₂⟩ := h
    unfold l r at *
    rw [abs_le]; constructor <;> linarith
  have hclose {u : ℝ} (h : u ∈ Icc l r) : |u-J.v 0| ≤ min ε (1/8) :=
    (ha.cell.close J hr.le hb (hs h)).trans hv.le
  have speed {u : ℝ} (h : u ∈ Icc l r) : Speed u :=
    Speed.of_close J ((hclose h).trans (min_le_right _ _))
  let b := fun u => U.run u a (duration u d)
  let p : ∀ u ∈ Icc l r, Leg F u a (b u) := fun _ h =>
    hf.leg (speed h).pc ((speed h).run_pos hd) ((speed h).time hd).2
  have hsafe (u : ℝ) (h : u ∈ Icc l r) : (p u h).On (fun q => ‖q‖ ≤ J.r) :=
    hf.leg_data (speed h).pc ((speed h).run_pos hd) ((speed h).time hd).2
  have hon (u : ℝ) (h : u ∈ Icc l r) :
      (p u h).On (TrialBound J .interval H B (straightCap B) R d a) := by
    have h₁ := (p u h).driven (speed h) rfl (hsafe u h) ha.cell hr.le hb (hs h)
    have h₂ := hg ha hf (fun h => h) (by rw [Leg.trip_time]; exact ((speed h).time hd).2) h₁
    exact h₂.1
  have hc : ContinuousOn b (Icc l r) :=
    hf.vary (by positivity) ht (Speed.cont_duration d (fun _ h => speed h))
      (fun _ h => (speed h).pc) (fun _ h => ⟨((speed h).run_pos hd).le,((speed h).time hd).2⟩)
  obtain ⟨σ,hσ,hm,hy⟩ := ha.cell.sign
  have hstep (u : ℝ) (h : u ∈ Icc l r) (τ : ℝ) (hτ : |τ| = 1)
      (heq : τ*(J.v a.1-u) = band B*d) : 0 ≤ σ*τ*((b u).2.1-z) := by
    apply (p u h).signed_step (speed h) rfl (hsafe u h) ha.cell hr.le hb hτ heq hσ hm hy _ ha.e hz
    intro t ht
    simpa [Kind.degree] using hh ha (hon u h _ ht) (speed h).pc
  have hl := hstep l (left_mem_Icc.mpr hlr) 1 (by norm_num) (by unfold l; ring)
  have h₁ := hstep r (right_mem_Icc.mpr hlr) (-1) (by norm_num) (by unfold r; ring)
  obtain ⟨u,h,heq⟩ := signed_intermediate (z := z) hlr hc.snd.fst hσ
    (by simpa using hl) (by linarith only [h₁])
  refine ⟨_,u,p u h,speed h,(hclose h).trans (min_le_left _ _),hs h,rfl,?_,heq,hon u h⟩
  have h₁ := J.ray_end (speed h).pc (hsafe u h)
  rw [show (p u h).h = duration u d by rfl,(speed h).move] at h₁
  exact h₁

end Switching.Two
