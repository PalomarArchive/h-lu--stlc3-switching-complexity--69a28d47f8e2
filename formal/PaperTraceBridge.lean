module
public import MCSSStatementBase

public import PaperTraceBound

@[expose] public section

/-! Transfer the untruncated transverse limit to the true scalar
comparison solution synchronized with each descending word. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}

variable {w₀ : Trip G α₀ 0 (0,0,z)} {w₁ : Trip (shadow G) α₀ 0 p₀} {J₀ : Shape G k}

structure TraceBridge (J : Shape G k) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (c ν K R L : ℝ) (w : Trip G α₀ 0 (0,0,z)) (v : Trip (shadow G) α₀ 0 p₀) : Prop where
  scalar : ScalarRead g ψ c ν L K v
  x : ∀ t ∈ Domain, ScalarRead.scaledX L v t = ScalarRead.scaledX L w t
  lip : LipschitzOnWith (K/c).toNNReal (scaledY ψ c L v) Domain
  derivative : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
    |deriv (scaledY ψ c L v) t-2*ν*ScalarRead.scaledX L w t| ≤ K/c*L
  l2 : (∫ t in (0:ℝ)..1, (scaledY ψ c L v t-(ScalarRead.scaledX L w t)^2)^2) ≤
    (2*(K/c)^2+2*(J.cap+1)/c^2)*L^2
  endpoint : |transverse ψ p₀| ≤ R*L^(2*k+2)
  near : ∀ {s p}, v.Trace s p → ∃ p', w.Trace s p' ∧
    |transverse ψ p/(c*L^2)-J.scaleY L p'| ≤ (K+R)/c*L

theorem ScalarRead.bridge (h : ScalarRead g ψ c ν L K w₁) (hK : 0 < K) (hR : 0 < R)
    (hψ : ψ 0 = 0) (hc : J₀.c₀ = c) (hw : Descent J₀ L w₀) (hL : L ≤ 1)
    (hp : Trip.Paired (fun q q' => q.1 = q'.1 ∧ |q.2.1-q'.2.1| ≤ R*L^(2*k+2)) w₀ w₁)
    (he : |w₀.energy-w₁.energy| ≤ 1*L^(2*k+1)) :
    TraceBridge J₀ g ψ c ν K R L w₀ w₁ := by
  have h₀ := hw.pos
  have hc' : 0 < c := hc ▸ J₀.cpos
  have hk := J₀.order
  have hh : w₁.energy ≤ (J₀.cap+1)*L^(2*k+1) := by
    linarith only [hw.energy,(abs_le.mp he).1]
  have hx (t : ℝ) (ht : t ∈ Domain) :
      ScalarRead.scaledX L w₁ t = ScalarRead.scaledX L w₀ t := by
    have ht' : L*t ∈ Icc 0 w₀.clock := by
      rw [hw.clock]
      exact ⟨mul_nonneg h₀.le ht.1,mul_le_of_le_one_right h₀.le ht.2⟩
    rw [scaledX,scaledX,(hp.read ht').1]
  refine ⟨h,hx,h.uniform hc' hK h₀,?_,?_,?_,?_⟩
  · filter_upwards [h.derivative hc' h₀] with t ht h'
    rw [← hx t (Ioo_subset_Icc_self h')]
    exact ht h'
  · have hi := h.l2_small hw.pc hc' hK h₀ hL hk (add_pos J₀.cap_pos one_pos) hh
    exact (intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t ht => by
      simp only [hx t (Ioo_subset_Icc_self ht)])).ge.trans hi
  · have h₁ : (0:ℝ) = p₀.1 := hp.last.1
    have h₂ : |(0:ℝ)-p₀.2.1| ≤ R*L^(2*k+2) := hp.last.2
    simpa [transverse,← h₁,hψ] using h₂
  intro s p hs
  obtain ⟨p',h',hx',he'⟩ := hp.trace hs
  refine ⟨p',h',?_⟩
  have h₁ := hs.on h.cubic
  have h₂ : |p'.2.1-p.2.1| ≤ R*L^3 :=
    he'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le hL (by omega)) hR.le)
  rw [Shape.scaleY,hc,hx',← sub_div,abs_div,abs_of_pos (show 0 < c*L^2 by positivity),
    div_le_iff₀ (by positivity),transverse]
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem Normal.bridges (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J : Shape (centered M ψ) k) (hc : J.c₀ = c) :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ ∀ᶠ L in 𝓝[>] 0,
      ∀ {α₀ : Alphabet} {z : ℝ} {w : Trip (centered M ψ) α₀ 0 (0,0,z)}, Descent J L w →
      (∃ p₀, ∃ v : Trip (shadow (centered M ψ)) α₀ 0 p₀, Synchronized w v) ∧
      ∀ {p₀} {v : Trip (shadow (centered M ψ)) α₀ 0 p₀}, Synchronized w v →
        TraceBridge J g ψ c ν K R L w v := by
  obtain ⟨K,hK,hh⟩ := N.scalar_read D₀ J
  obtain ⟨U⟩ := room_exists J
  have hR := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) U.Lpos) J.cap_pos
  refine ⟨K,_,hK,hR,?_⟩
  filter_upwards [J.scalar_exists,U.near_shadow one_pos,hh,small_lt one_pos]
    with L hs hu ha hL α₀ z w hw
  refine ⟨hs w hw.pc hw.time,?_⟩
  intro p₀ v hp
  have h := ha v hw.pc (hp.counts.1.symm.trans hw.time) hp.last.symm
  exact h.bridge hK hR D₀.origin.1 hc hw hL.le (hu hw hp).1 (hu hw hp).2

end Switching.Two.Paper
