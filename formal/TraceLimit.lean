module
public import MCSSStatementBase

public import TracePay
public import SharpFunctions

@[expose] public section

/-! Weak convergence of the normalized active occupation integrals,
including all positive real moments on one and the same subsequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

namespace NegativeWords
variable {S : NegativeWords F i}

def Converges (S : NegativeWords F i) (g : ℝ → ℝ) : Prop :=
  ∀ χ : ℝ → ℝ, Continuous χ → Tendsto
    (fun n => (S.trip n).test (S.L n) χ) atTop (𝓝 (∫ t in (0:ℝ)..1, χ (g t)))

theorem Approximates.converges (h : S.Approximates J g) (hg : Curve J.ν g) :
    S.Converges g := by
  intro χ hχ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨M,δ,hM,hδ,hh⟩ := test_charge hχ J.cover h₀
  have hcap := J.cap_pos
  have hk := J.order
  have hc := J.cpos
  have h₁ := small_pow (M*J.cap) (show 0 < ε/3*J.c₀^2 by positivity) (show 5 < 2*k+1 by omega)
  filter_upwards [S.descents J,h _ hδ,S.small.eventually h₁] with n hw h₂ h₃
  let L := S.L n
  let w := S.trip n
  let K := M/(J.c₀^2*L^4)
  have hL : 0 < L := hw.pos
  have h₄ : K*w.energy/L ≤ ε/3 := by
    unfold K
    rw [div_le_iff₀ hL,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change M*J.cap*L^(2*k+1) ≤ ε/3*J.c₀^2*L^5 at h₃
    have h₅ : w.energy ≤ J.cap*L^(2*k+1) := hw.energy
    linarith only [h₃,mul_le_mul_of_nonneg_left h₅ hM.le]
  have ht {s : ℝ} {q : State} (hs : w.Trace s q) :
      |χ (|q.1|/L)-χ (g (s/L))| ≤ ε/3+K*errSq q := by
    have hi := hs.mem hw.pc
    rw [hw.clock] at hi
    have hm : s/L ∈ Domain := ⟨div_nonneg hi.1 hL.le,(div_le_one hL).mpr hi.2⟩
    have hq := hs.on hw.tube
    have h₅ := hh (|q.1|/L) ⟨by positivity,hq.X hL⟩ (J.scaleQ L q)
      ⟨Real.sqrt_nonneg _,hq.Q hL⟩ (g (s/L)) (hg.range hm) (h₂ hs)
    apply h₅.trans
    have h₆ := mul_le_mul_of_nonneg_left (J.gap q hL) hM.le
    unfold K
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add le_rfl h₆
  have h₅ := hw.test hχ (hg := hχ.comp hg.cont) (g := fun t => χ (g t)) ht
  rw [Real.dist_eq]
  exact h₅.trans_lt (by change ε/3+K*w.energy/L < ε; linarith only [he,h₄])

def moment (g : ℝ → ℝ) (r : ℝ) := ∫ t in (0:ℝ)..1, (g t)^r

theorem Converges.moment (h : S.Converges g) (hr : 0 < r) :
    Tendsto (fun n => (S.trip n).test (S.L n) (fun x => x^r)) atTop
      (𝓝 (NegativeWords.moment g r)) := h _ (Real.continuous_rpow_const hr.le)

theorem Converges.low (h : S.Converges g) :
    Tendsto (fun n => (S.trip n).normA i (S.L n)) atTop (𝓝 (NegativeWords.moment g i.α)) :=
  h.moment i.αpos

theorem Converges.high (h : S.Converges g) (k : ℕ) :
    Tendsto (fun n => (S.trip n).normB k (S.L n)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, (g t)^(2*k))) := by
  apply (h (fun x => x^(2*k)) (continuous_id.pow _)).congr'
  filter_upwards [S.small.eventually small_pos] with n hn
  rw [Trip.test,(S.trip n).high_scale k hn,mul_div_cancel_left₀ _ hn.ne']
end NegativeWords

end Switching.Two
