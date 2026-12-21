module
public import MCSSStatementBase

public import PaperMismatch

@[expose] public section

/-! Uniform derivative control at the actual midpoint of a retained
piece, including the endpoint case and both signs of the second jet. -/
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
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection

theorem remainder_bound (D₀ : Data g H ψ k c ν ν₁ β d) (hK : 0 < K) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {X E h b}, ArcData g ψ X E K L h b → |b| ≤ 1 →
      ∀ t ∈ Icc 0 h, |remainder g ψ X E b t| ≤ 2*(2*c+1+K) := by
  have h₁ : ∀ᶠ x in 𝓝 (0:ℝ), |deriv ψ x| < 1 :=
    D₀.curve.deriv.continuousAt.abs.eventually (gt_mem_nhds (by simp [D₀.origin.2.1]))
  have h₂ : ∀ᶠ x in 𝓝 (0:ℝ), |deriv (deriv ψ) x| < 2*c+1 :=
    D₀.curve.deriv.deriv.continuousAt.abs.eventually
      (gt_mem_nhds (by dsimp only; rw [D₀.origin.2.2,abs_of_pos (mul_pos two_pos D₀.signs.1)]; linarith))
  filter_upwards [near_box (h₁.and h₂) 1,small_mul 2 (show 0 < 1/K by positivity),
    small_mul (4*K) one_pos] with L hl h₀ hs X E h b W hb t ht
  simp only [one_mul] at hl
  obtain ⟨h₃,h₄⟩ := hl _ (W.x _ ht)
  have hw := (abs_le.mp (W.factor_bound h₀.le ht)).2
  have hc : |alongCoeff g ψ X E t| ≤ K := (W.patch t ht).bound
  rw [remainder,abs_mul,abs_of_pos (weight_pos _ _)]
  apply mul_le_mul (by linarith only [hw,hs]) _ (abs_nonneg _) two_pos.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hb).trans h₄.le)
    ((mul_le_of_le_one_right (abs_nonneg _) h₃.le).trans hc)

theorem coefficient (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) (hK : 0 < K)
    (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {X E h b}, ArcData g ψ X E K L h b →
      |b| ≤ 1 → h ≤ ζ*L → Pick i g ψ X ν ζ L h b →
      ∀ t ∈ Icc 0 h, |term i g ψ X E b t-lead c ν ν₁ i*X t| ≤ ε*L := by
  obtain ⟨r,hr,hr'⟩ := principal_near D₀ i (half_pos he)
  let C := 2*(2*c+1+K)
  have hC : 0 < C := by have := D₀.signs.1; unfold C; positivity
  let η := min r (ε/2/C)
  have hη : 0 < η := lt_min hr (by positivity)
  have h₁ : C*η ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨ζ,hζ,hz⟩ := mismatch D₀ i hη
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [small_pos,hz,remainder_bound D₀ hK,small_mul (4*K) hr,small_lt hr,
    small_mul 2 (show 0 < 1/K by positivity)] with L hL hl h₂ h₃ h₄ h₅ X E h b W hb hh hp t ht
  obtain ⟨h₆,h₇⟩ := hl W hb hh hp
  have h₈ := hr' _ _ _ ((W.x t ht).trans h₄.le) ((W.factor_bound h₅.le ht).trans h₃.le)
    (h₆.trans (min_le_left _ _))
  have h₉ := mul_le_mul h₈ (W.x _ ht) (abs_nonneg _) (half_pos he).le
  have h₁₀ := mul_le_mul (h₂ W hb t ht) (h₇ t ht) (abs_nonneg _) hC.le
  rw [decompose D₀ hp,add_sub_right_comm,← sub_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add h₉ h₁₀).trans
  change ε/2*L+C*(η*L) ≤ ε*L
  linarith only [mul_le_mul_of_nonneg_right h₁ hL.le]

theorem ArcData.exposed (W : ArcData g ψ X E K L h b) (hb : |b| ≤ 1)
    (hx : Exposed X δ L h) (hh : h ≤ δ*L) (ht : t ∈ Icc 0 h) :
    δ*L ≤ |X t| := by
  have hp := W.active.pos
  rcases le_max_iff.mp hx with h₁|h₁
  · have ha := W.diam hb ht (left_mem_Icc.mpr hp.le)
    linarith only [abs_sub_abs_le_abs_sub (X 0) (X t),ha,h₁,hh]
  have ha := W.diam hb ht (right_mem_Icc.mpr hp.le)
  linarith only [abs_sub_abs_le_abs_sub (X h) (X t),ha,h₁,hh]

def Kept (i : Kind) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (ν δ ζ L : ℝ)
    (v : Leg G u a₀ b₀) :=
  Exposed (legX v) δ L (length v) ∧ Pick i g ψ (legX v) ν ζ L (length v) (activeSlope u)

theorem Setup.midpoint (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {u a b} {v : Leg G u a b},
      Short J₀ D r L v → 0 < wt u → Kept i g ψ ν δ ζ L v →
      δ*L ≤ |middle v| ∧ ∀ t ∈ Icc 0 (length v),
        δ*L ≤ |legX v t| ∧ |legX v t-middle v| ≤ ε*L ∧
        |term i g ψ (legX v) (legE v) (activeSlope u) t-lead c ν ν₁ i*middle v| ≤ ε*L := by
  have hv := D₀.signs.2.1
  obtain ⟨ζ,hζ,hz⟩ := coefficient D₀ i P₀.positive (half_pos he)
  have hu := abs_pos.mpr (lead_ne D₀ i)
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [small_pos,hz,P₀.fast D hv.1 hζ,P₀.fast D hv.1 hδ,
    P₀.fast D hv.1 he,P₀.fast D hv.1 (div_pos (half_pos he) hu)]
    with L hL hl h₀ h₁ h₂ h₃ u a b v V hp hx
  have ha := P₀.arc V hp
  have hb := hx.2.speed hv.2
  have hh := ha.active.pos
  have ht₀ : length v/2 ∈ Icc 0 (length v) := ⟨(half_pos hh).le,(half_lt_self hh).le⟩
  have hb' : |activeSlope u| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hb,hv.1],(active_slope V.input hp).2⟩
  have hh' {s : ℝ} (hs : s ∈ Icc 0 (length v)) := ha.exposed hb' hx.1 (h₁ V hp hb) hs
  refine ⟨hh' ht₀,?_⟩
  intro t ht
  have hm : |legX v t-middle v| ≤ length v := ha.diam hb' ht₀ ht
  refine ⟨hh' ht,hm.trans (h₂ V hp hb),?_⟩
  apply (abs_sub_le _ (lead c ν ν₁ i*legX v t) _).trans
  rw [← mul_sub,abs_mul]
  have h₄ := hl ha hb' (h₀ V hp hb) hx.2 t ht
  have h₅ := mul_le_mul_of_nonneg_left (hm.trans (h₃ V hp hb)) hu.le
  rw [← mul_assoc,mul_div_cancel₀ _ hu.ne'] at h₅
  linarith only [h₄,h₅]

end Selection

end Switching.Two.Paper
