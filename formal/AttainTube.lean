module
public import MCSSStatementBase

public import AttainGrid

@[expose] public section

/-! Uniform estimates for trial words on one cell. No trial is assumed
to hit its target. The vertical increment is paid per unit horizontal
width, even on the first and last cells of the mesh. -/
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


theorem Grid.node (i : Kind) (hk : 4 ≤ k) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ}, Grid i k H R d → R^(2*k) ≤ ε*d^(i.degree+1) := by
  filter_upwards [small_pos,small_lt one_pos,tiny i hk H one_pos,
    small_pow (H^2) he (by omega : (k-1)*2 < 2*k)] with R hR hr hh hp d hg
  have hd := hg.pos
  have hd₁ : d ≤ 1 := by linarith only [hh hg,hr]
  have h₁ := pow_le_pow_left₀ (by positivity) hg.large 2
  rw [mul_pow,← pow_mul,← pow_mul] at h₁
  have h₂ := pow_le_pow_of_le_one hd.le hd₁
    (by have := i.degree_pos; omega : i.degree+1 ≤ i.degree*2)
  have hh₀ : 0 < H := pos_of_mul_pos_left ((pow_pos hR (k-1)).trans_le hg.large)
    (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hh₀ 2)
  linarith only [hp,mul_le_mul_of_nonneg_left h₁ he.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos he (pow_pos hh₀ 2)).le]

def spread (i : Kind) (x d : ℝ) := extent x d*d^i.degree
def driftCap (B D : ℝ) := 2*(B+8*D+1)
def stepCap (J : Shape F k) (H B D : ℝ) :=
  8*J.M*(2*(driftCap B D*H)^2+2*9^(2*k)+2)

theorem Cell.spread_pos (hc : Cell R d x) (i : Kind) : 0 < spread i x d :=
  mul_pos hc.positive (pow_pos hc.step _)
theorem Cell.spread_le (hc : Cell R d x) (hg : Grid i k H R d) (hk : 4 ≤ k) (hr : 0 < R) :
    spread i x d ≤ H*R^k :=
  (mul_le_mul_of_nonneg_right hc.radius (pow_pos hc.step _).le).trans (hg.spread hk hr)

structure TrialBound (J : Shape F k) (i : Kind) (H B D R d : ℝ) (a q : State) : Prop where
  safe : ‖q‖ ≤ J.r
  x : |q.1| ≤ 9*extent a.1 d
  e : |q.2.1| ≤ driftCap B D*spread i a.1 d
  w : |q.2.2| ≤ 2*R^(2*k)
  cost : |q.2.2-a.2.2| ≤ stepCap J H B D*d*R^(2*k)

variable {D : ℝ}
theorem drift_pos (hb : 0 < B) (hd : 0 < D) : 0 < driftCap B D := by
  unfold driftCap; positivity
theorem step_pos (J : Shape F k) (H B D : ℝ) : 0 < stepCap J H B D := by
  have := J.Mpos
  unfold stepCap; positivity

def Driven (J : Shape F k) (i : Kind) (D d : ℝ) (w : Trip F C a b) : Prop :=
  ∀ E W : ℝ, w.On (Tube E W) →
    w.On (fun q => |q.2.1-a.2.1| ≤ 8*D*spread i a.1 d+J.M*w.time*(E+W))

theorem Trial.bounds (U : Room J) (i : Kind) (H : ℝ) (hB : 0 < B) (hD : 0 < D) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ} {a b : State} {C : Alphabet} {w : Trip F C a b},
      Trial i k H B R d a → U.Fits a (8*d) → (∀ {u}, C u → PC u) → w.time ≤ 8*d →
      Driven J i D d w → w.On (TrialBound J i H B D R d a) := by
  have hm := J.Mpos
  have hk := J.order
  have hs := drift_pos hB hD
  let V : ℝ := 1+2*9^(2*k)
  have hV : 0 < V := by unfold V; positivity
  let Z := 8*J.M*(2*(driftCap B D*H)^2+2*9^(2*k))
  filter_upwards [small_pos,small_mul (8*J.M) (show (0:ℝ)<1/16 by norm_num),
    Grid.node i hk H (show 0 < 1/V by positivity),small_mul Z (show (0:ℝ)<1/2 by norm_num)]
    with R hR h₁ h₂ h₃ d a b C w ha hf hc ht hD'
  have hd := ha.grid.pos
  have hdR := ha.cell.width
  have hr := ha.cell.positive
  have hu := ha.cell.spread_pos i
  have h₄ : J.M*w.time ≤ 1/16 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left (ht.trans
      (mul_le_mul_of_nonneg_left hdR (by norm_num))) hm.le]
  have h₅ : V*R^(2*k) ≤ spread i a.1 d := by
    have h := mul_le_mul_of_nonneg_left (h₂ ha.grid) hV.le
    rw [← mul_assoc,mul_one_div_cancel hV.ne',one_mul,pow_succ] at h
    apply h.trans
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right ha.cell.span (pow_pos hd _).le
  have hq := hf.stays w hc ht
  have hsafe := hq.imp (Q := fun q => ‖q‖ ≤ J.r) (fun _ h => h.trans U.data)
  have hunit := hq.imp (Q := fun q => ‖q‖ ≤ 1) (fun _ h => h.trans U.one)
  have hx : w.On (fun q => |q.1| ≤ 9*extent a.1 d) :=
    (J.radius w hc hsafe).imp fun _ h => by
      linarith only [h,ht,ha.cell.span,show |a.1| ≤ extent a.1 d from le_max_left _ _]
  have hx' := hx.imp (Q := fun q => |q.1| ≤ 9*R) (fun _ h =>
    h.trans (mul_le_mul_of_nonneg_left ha.cell.radius (by norm_num)))
  obtain ⟨E,W,he,he',hw,_,hEW,hE,hW⟩ := w.two_max hunit
  have he₁ : E ≤ B*spread i a.1 d+8*D*spread i a.1 d+(E+W)/16 := by
    apply hE
    have he₀ : |a.2.1| ≤ B*spread i a.1 d := by rw [spread,← mul_assoc]; exact ha.e
    exact (hD' E W hEW).imp fun q h => (abs_triangle _ a.2.1).trans (by
      linarith only [h,he₀,mul_le_mul_of_nonneg_right h₄ (add_nonneg he hw)])
  have hw₁ := J.z_swing w hc hsafe hunit hx' hEW
  have hw₂ : W ≤ J.M*(2*E^2+2*(9*R)^(2*k)+W)*w.time+R^(2*k) :=
    hW _ (hw₁.imp fun _ h => (abs_triangle _ a.2.2).trans (add_le_add h ha.w))
  have hw₃ : W ≤ (2*E+W)/16+spread i a.1 d := by
    rw [mul_pow] at hw₂
    unfold V at h₅
    have ho := mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ 2*E^2+2*(9^(2*k)*R^(2*k))+W by positivity)
    linarith only [ho,hw₂,h₅,mul_le_of_le_one_right he he',
      show 0 ≤ 9^(2*k)*R^(2*k) by positivity]
  have he₂ : E ≤ driftCap B D*spread i a.1 d := by
    unfold driftCap
    linarith only [he₁,hw₃,he,hw,hu,mul_pos hB hu,mul_pos hD hu]
  have he₃ : E^2 ≤ (driftCap B D*H)^2*R^(2*k) := by
    rw [mul_comm 2 k,pow_mul,← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ he (he₂.trans (mul_le_mul_of_nonneg_left
      (ha.cell.spread_le ha.grid hk hR) hs.le)) 2
  have hw₄ : W ≤ 2*R^(2*k) := by
    rw [mul_pow] at hw₂
    have ht₀ : w.time ≤ 8*R := by linarith only [ht,hdR]
    have hh := mul_le_mul_of_nonneg_right h₃.le (pow_pos hR (2*k)).le
    unfold Z at hh
    have h₆ := mul_le_mul_of_nonneg_left ht₀
      (show 0 ≤ J.M*(2*E^2+2*(9^(2*k)*R^(2*k))) by positivity)
    linarith only [hw₂,h₆,hh,mul_le_mul_of_nonneg_right h₄ hw,
      mul_le_mul_of_nonneg_left he₃ (mul_pos hm hR).le,pow_pos hR (2*k)]
  have hcost : J.M*(2*E^2+2*(9*R)^(2*k)+W)*w.time ≤ stepCap J H B D*d*R^(2*k) := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    rw [mul_pow,stepCap]
    linarith only [mul_le_mul_of_nonneg_left he₃ (mul_pos hm hd).le,
      mul_le_mul_of_nonneg_left hw₄ (mul_pos hm hd).le]
  exact (((hsafe.and hx).and hEW).and hw₁).imp fun _ h =>
    ⟨h.1.1.1,h.1.1.2,h.1.2.1.trans he₂,h.1.2.2.trans hw₄,h.2.trans hcost⟩

end Switching.Two
