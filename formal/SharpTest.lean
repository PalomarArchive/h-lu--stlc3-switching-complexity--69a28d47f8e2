module
public import MCSSStatementBase

public import SharpPrimitive

@[expose] public section

/-! Quantitative occupation estimate at the actual maximum. The test is
evaluated on |x|/L, not on an assumed limit of a family of curves. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem Trip.attains (w : Trip F C a b) {f : State → ℝ} (hf : Continuous f) :
    ∃ q : State, w.On (fun y => f y ≤ f q) ∧ ∀ P : State → Prop, w.On P → P q := by
  induction w with
  | nil a => exact ⟨a,le_rfl,fun _ h => h⟩
  | cons _ v w ih =>
    obtain ⟨q,hq,hm⟩ := ih
    obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr v.pos.le)
      (hf.comp_continuousOn v.cont)
    rcases le_total (f (v.g t)) (f q) with h₁|h₁
    · refine ⟨q,?_,?_⟩
      · rw [Trip.On]; exact ⟨fun _ hs => (h hs).trans h₁,hq⟩
      · intro P hp; rw [Trip.On] at hp; exact hm _ hp.2
    · refine ⟨v.g t,?_,?_⟩
      · rw [Trip.On]; exact ⟨fun _ hs => h hs,hq.imp (fun _ hx => hx.trans h₁)⟩
      · intro P hp; rw [Trip.On] at hp; exact hp.1 _ ht

structure PeakQ (J : Shape F k) (L R : ℝ) (w : Trip F C a b) : Prop where
  mem : R ∈ Icc 0 J.cover
  bound : w.On (fun q => J.scaleQ L q ≤ R)
  peak : ∀ P : State → Prop, w.On P → ∃ q, P q ∧ J.scaleY L q = R^2

theorem Descent.peakQ {w : Trip F C 0 (0,0,z)} (hw : Descent J L w) :
    ∃ R : ℝ, PeakQ J L R w := by
  obtain ⟨q,hq,hm⟩ := w.attains (J.alongY L).cont
  have h₀ : 0 ≤ J.scaleY L q := by
    have he := hq.left
    simpa [Shape.scaleY] using he
  exact ⟨J.scaleQ L q,⟨Real.sqrt_nonneg _,(hm _ hw.tube).Q hw.pos⟩,
    hq.imp (fun _ h => Real.sqrt_le_sqrt h),fun _ hp => ⟨q,hm _ hp,(Real.sq_sqrt h₀).symm⟩⟩

theorem Along.const_mul {f : State → ℝ} {φ : ℝ → State → ℝ} (h : Along F f φ) (r : ℝ) :
    Along F (fun q => r*f q) (fun u q => r*φ u q) :=
  ⟨continuous_const.mul h.cont,fun v t ht => (h.diff v t ht).const_mul r⟩

namespace MomentTest
variable {f g : ℝ → ℝ → ℝ} (D : MomentTest f g)
include D

theorem penalty (H : ℝ) (hd : 0 < δ) (hn : 0 < ν) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ R ∈ Icc 0 H, ∀ Q ∈ Icc 0 R, ∀ X ∈ Icc 0 H,
      ν*f R Q*X/max δ Q ≤ ν*f R X+ε+M*(Q-X)^4 := by
  let S := (Icc 0 H ×ˢ Icc 0 H ×ˢ Icc 0 H) ∩ {p : State | p.2.1 ≤ p.1}
  have hs : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))
  let r := fun p : State =>
    ν*f p.1 p.2.1*p.2.2/max δ p.2.1-ν*f p.1 p.2.2
  have hc : Continuous r := by
    have hf : Continuous (fun p : State => f p.1 p.2.1) :=
      D.cont.comp (continuous_fst.prodMk continuous_snd.fst)
    have hg : Continuous (fun p : State => f p.1 p.2.2) :=
      D.cont.comp (continuous_fst.prodMk continuous_snd.snd)
    exact ((continuous_const.mul hf).mul continuous_snd.snd |>.div
      (continuous_const.max continuous_snd.fst) (fun _ => by dsimp; positivity)).sub
      (continuous_const.mul hg)
  let c := fun p : State => (p.2.1-p.2.2)^4
  have h₀ (p : State) (hp : p ∈ S) (h : c p ≤ 0) : r p ≤ 0 := by
    have h₁ : p.2.1 = p.2.2 := sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero (le_antisymm h (show 0 ≤ c p by unfold c; positivity)))
    unfold r
    rw [← h₁,sub_nonpos,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg hn.le (D.nonneg _ _ ⟨hp.1.2.1.1,hp.2⟩))
  obtain ⟨M,hM,hb⟩ := compact_charge hs hc.continuousOn
    (g := c) (by unfold c; fun_prop) (by intros; unfold c; positivity) h₀ he
  refine ⟨M,hM,?_⟩
  intro R hR Q hQ X hX
  have h := hb (R,Q,X) ⟨⟨hR,⟨hQ.1,hQ.2.trans hR.2⟩,hX⟩,hQ.2⟩
  simp only [r,c] at h
  linarith only [h]

theorem pointwise (J : Shape F k) (hd : 0 < δ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in 𝓝[>] 0, ∀ R ∈ Icc 0 J.cover, ∀ q : State,
      Regime J J.cap L q → J.scaleQ L q ≤ R → ∀ u, PC u →
      |L*(cutoff f δ R (J.scaleY L q)*J.rateY L u q)| ≤
      J.ν*(wt u*f R (|q.1|/L)) + ε + M/(J.c₀^2*L^4)*(wt u*errSq q) := by
  obtain ⟨N,hN,hb⟩ := D.bound J.cover
  have hn : 0 < N := by linarith
  obtain ⟨M,hm,hM⟩ := D.penalty J.cover hd J.νpos (show 0 < ε/2 by positivity)
  let η := ε*δ/N
  have hη : 0 < η := by unfold η; positivity
  refine ⟨M,hm,?_⟩
  filter_upwards [small_pos,J.rateY_bound hη] with L hL h R hR q hq hQ u hu
  let Q := J.scaleQ L q
  let X := |q.1|/L
  have hQ₀ : Q ∈ Icc 0 R := ⟨Real.sqrt_nonneg _,hQ⟩
  have hX₀ : X ∈ Icc 0 J.cover := ⟨by unfold X; positivity,hq.X hL⟩
  have hmax : 0 < max δ Q := lt_of_lt_of_le hd (le_max_left _ _)
  have hp := D.nonneg _ _ hQ₀
  have h₁ : 0 ≤ cutoff f δ R (J.scaleY L q) := div_nonneg hp (by unfold Q at *; positivity)
  have h₂ : cutoff f δ R (J.scaleY L q)*η ≤ ε/2 := by
    change f R Q/(2*max δ Q)*η ≤ ε/2
    have hf := (le_abs_self _).trans (hb _ hR Q ⟨hQ₀.1,hQ.trans hR.2⟩)
    have hh : f R Q/(2*max δ Q) ≤ N/(2*δ) := by gcongr; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hh hη.le).trans (le_of_eq (by unfold η; field_simp))
  obtain ⟨h₃,h₄⟩ := wt_mem hu
  have h₅ := hM _ hR _ hQ₀ _ hX₀
  have h₆ := mul_le_mul_of_nonneg_left ((J.gap q hL).trans le_rfl) hm.le
  change M*(Q-X)^4 ≤ M*(errSq q/(J.c₀^2*L^4)) at h₆
  have h₇ := mul_le_mul_of_nonneg_left (h₅.trans
    (add_le_add le_rfl h₆)) h₃
  rw [abs_mul,abs_of_pos hL,abs_mul,abs_of_nonneg h₁,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (h q hq u hu) h₁).trans
  rw [mul_add,show cutoff f δ R (J.scaleY L q)*(2*J.ν*wt u*(|q.1|/L)) =
    wt u*(J.ν*f R Q*X/max δ Q) by unfold cutoff Q X Shape.scaleQ; ring]
  change _ ≤ J.ν*(wt u*f R X)+ε+M/(J.c₀^2*L^4)*(wt u*errSq q)
  simp only [div_eq_mul_inv] at h₇ ⊢
  linarith only [h₂,h₇,mul_le_mul_of_nonneg_right h₄ he.le]
end MomentTest

end Switching.Two
