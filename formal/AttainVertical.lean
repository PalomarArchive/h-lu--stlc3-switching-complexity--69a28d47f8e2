module
public import MCSSStatementBase

public import AttainMoment

@[expose] public section

/-! Each cell stays in the regime of the vertical expansion and in the
region where adjacent equal arcs may be joined. -/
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


namespace Jet
variable (A : Jet J)
def cellCap (i : Kind) (H W : ℝ) := 9+A.errCap i*H+W+A.shiftCap i H
def energyCap (i : Kind) (H : ℝ) := A.boundaryCost i*H^2/A.β
def loss (i : Kind) (H : ℝ) := A.modelError i*H^2+9*A.d+A.energyCap i H+8
def border (i : Kind) (H : ℝ) := A.boundaryCost i*H^2

theorem energy_nonneg (i : Kind) (H : ℝ) : 0 ≤ A.energyCap i H := by
  have := A.boundary_pos i; have := A.βpos; unfold energyCap; positivity

theorem loss_pos (i : Kind) (H : ℝ) : 0 < A.loss i H := by
  have := A.energy_nonneg i H; have := A.dpos; have := A.error_pos i
  unfold loss; positivity

theorem cap_pos (i : Kind) (hH : 0 < H) (hW : 0 < W) : 0 < A.cellCap i H W := by
  have := A.err_pos i; have := A.shift_pos i H; unfold cellCap; positivity
end Jet

theorem Regime.regular (J : Shape F k) (_hH : 0 < H) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {q}, Regime J H R q → Regular F q := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp J.regular
  filter_upwards [small_power H hr (show 0 < 1 by decide),small_power H hr (show 0 < 2 by decide),
    small_power H hr (show 0 < 2*k+1 by omega)] with R hx he hw q hq
  apply h
  rw [mem_closedBall_zero_iff,box]
  rw [pow_one] at hx
  exact ⟨hq.x.trans hx,hq.e.trans he,hq.w.trans hw⟩

theorem Grid.weight (hg : Grid i k H R d) (hk : 4 ≤ k) :
    R^2*d^i.j ≤ H^2*d*R^(2*k) := by
  rw [Kind.j,pow_succ d]
  linarith only [mul_le_mul_of_nonneg_right (hg.cost hk) hg.pos.le]

namespace Shot
variable (p : Shot A i H R d δ a z)

theorem regime (hg : Grid i k H R d) (hc : Cell R d a.1) (hH : 0 < H)
    (hR : 0 < R) (hr : R ≤ 1) (hW : 0 < W) (hw : |a.2.2| ≤ W*R^(2*k+1)) :
    p.w.On (Regime J (A.cellCap i H W) R) := by
  have he := A.err_pos i
  have hs := A.shift_pos i H
  have hk := J.order
  apply p.tube.imp
  intro q hq
  refine ⟨hq.safe,hq.x.trans ?_,hq.e.trans ?_,(abs_triangle _ a.2.2).trans ?_⟩
  · apply mul_le_mul _ hc.radius hc.positive.le (A.cap_pos i hH hW).le
    unfold Jet.cellCap
    linarith only [mul_pos he hH,hW,hs]
  · apply (mul_le_mul_of_nonneg_left (hc.spread_le hg hk hR) he.le).trans
    rw [← mul_assoc]
    apply mul_le_mul _ (pow_le_pow_of_le_one hR.le hr (show 2 ≤ k by omega))
      (by positivity) (A.cap_pos i hH hW).le
    unfold Jet.cellCap; change A.errCap i*H ≤ _; linarith
  · apply (add_le_add hq.cost hw).trans
    change A.shiftCap i H*d*R^(2*k)+_ ≤ _
    rw [Jet.cellCap,pow_succ R (2*k)]
    linarith only [mul_le_mul_of_nonneg_left hc.width (mul_pos hs (pow_pos hR (2*k))).le,
      pow_pos hR (2*k+1),show 0 < A.errCap i*H*R^(2*k)*R by positivity,
      show 0 < R^(2*k)*R by positivity]

theorem energy (hg : Grid i k H R d) (hc : Cell R d a.1) :
    p.w.energy ≤ A.energyCap i H*d*R^(2*k) := by
  have hb := A.boundary_pos i
  have h := p.coarse hc
  apply le_of_mul_le_mul_left _ A.βpos
  rw [Jet.energyCap,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ A.βpos.ne']
  linarith only [h,mul_le_mul_of_nonneg_left (hg.weight J.order) hb.le]

theorem vertical (A : Jet J) (i : Kind) (hH : 0 < H) (hW : 0 < W) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d δ z : ℝ} {a : State} (p : Shot A i H R d δ a z),
      Grid i k H R d → Cell R d a.1 → |a.2.2| ≤ W*R^(2*k+1) →
      |activeFactor p.u-1/J.ν| ≤ ε →
      p.w.On (Regular F) ∧ p.b.2.2-a.2.2 ≤ A.β*p.w.energy-
        A.d/J.ν*(Kind.antiHigh k p.b.1-Kind.antiHigh k a.1)+
        ε*(9*A.d+A.energyCap i H+8)*d*R^(2*k) := by
  have hc := A.cap_pos i hH hW
  have hD := A.dpos
  filter_upwards [small_pos,small_lt one_pos,Regime.regular J hc,A.expansion hc he,
    Shot.amplitude J i H he] with R hR hr hr' hx hm d δ z a p hg hcell hw hv
  have hs := p.regime hg hcell hH hR hr.le hW hw
  refine ⟨hs.imp (fun _ h => hr' h),?_⟩
  have h₁ := (abs_le.mp (hx p.w i.pc hs)).2
  have h₂ := hm p hg hcell hv
  have h₃ := p.time.le.trans (p.speed.time hg.pos).2
  rw [p.x,show A.d/J.ν = A.d*(1/J.ν) by ring]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hD.le,
    mul_le_mul_of_nonneg_left (p.energy hg hcell) he.le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos he (pow_pos hR (2*k))).le]
end Shot

end Switching.Two
