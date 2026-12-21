module
public import MCSSStatementBase

public import PaperLeading

@[expose] public section

/-! Transfer a single meeting of the optimal slope to the whole
short piece, then split the exact derivative into its principal term
and the multiple of the slope mismatch. -/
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


def choice (i : Kind) (ν b : ℝ) := unitPrice i ν b
def gap (i : Kind) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (x b : ℝ) :=
  unitPrice i 0 (velocity g ψ x-b)
def remainder (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (b t : ℝ) :=
  weight (alongCoeff g ψ X E) t*
    (b*deriv (deriv ψ) (X t)-alongCoeff g ψ X E t*deriv ψ (X t))

theorem decompose (D₀ : Data g H ψ k c ν ν₁ β d)
    (hP : Pick i g ψ X ν ζ L h b) (E : ℝ → ℝ) (t : ℝ) :
    term i g ψ X E b t =
      principal g ψ i (X t,weight (alongCoeff g ψ X E) t,choice i ν b)*X t +
      remainder g ψ X E b t*gap i g ψ (X t) b := by
  have he : X t*dslope (deriv ψ) 0 (X t) = deriv ψ (X t) := by
    simpa [D₀.origin.2.1] using sub_smul_dslope (deriv ψ) 0 (X t)
  cases i with
  | ends =>
    change b = 1 at hP
    subst b
    simp only [term,weightedRate,principal,gap,unitPrice,← he]
    ring
  | interval =>
    simp only [term,weightedSecond,principal,choice,gap,unitPrice,remainder,← he]
    ring

theorem ArcData.diam (W : ArcData g ψ X E K L h b) (hb : |b| ≤ 1)
    (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) : |X t-X s| ≤ h := by
  rw [W.change hs ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
    (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩)

theorem mismatch (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {X E h b K}, ArcData g ψ X E K L h b →
      |b| ≤ 1 → h ≤ ζ*L → Pick i g ψ X ν ζ L h b →
      |choice i ν b-ν| ≤ η ∧ ∀ t ∈ Icc 0 h, |gap i g ψ (X t) b| ≤ η*L := by
  obtain ⟨P,S,hS,hP⟩ := (D₀.active.1.contDiffAt (n := 1)).exists_lipschitzOnWith
  let ζ := η/(P+1:ℝ)
  have hz : 0 < ζ := by unfold ζ; positivity
  have he : (P+1:ℝ)*ζ = η := mul_div_cancel₀ _ (by positivity)
  refine ⟨ζ,hz,?_⟩
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), x ∈ S := hS
  filter_upwards [small_pos,near_box hs 1,small_mul (P+ζ) hη]
    with L hL hl h₀ X E h b K W hb hh h'
  simp only [one_mul] at hl
  cases i with
  | ends => simp [choice,unitPrice,gap,hη.le,mul_nonneg hη.le hL.le]
  | interval =>
    obtain ⟨_,s,hs',hg⟩ := (show Matching g ψ X ν ζ L h b from h')
    have h₁ := hl _ (W.x _ hs')
    constructor
    · have h₂ := hP.norm_sub_le h₁ (mem_of_mem_nhds hS)
      simp only [Real.norm_eq_abs,D₀.active.2.1,sub_zero] at h₂
      change |b-ν| ≤ η
      apply (abs_sub_le b (velocity g ψ (X s)) ν).trans
      rw [abs_sub_comm b]
      linarith only [hg,h₂,h₀,mul_le_mul_of_nonneg_left (W.x _ hs') P.coe_nonneg]
    intro t ht
    have h₂ := hP.norm_sub_le (hl _ (W.x _ ht)) h₁
    simp only [Real.norm_eq_abs] at h₂
    change |velocity g ψ (X t)-b| ≤ η*L
    apply (abs_sub_le _ (velocity g ψ (X s)) _).trans
    linarith only [h₂,hg,mul_le_mul_of_nonneg_left ((W.diam hb hs' ht).trans hh) P.coe_nonneg,
      congrArg (fun x => x*L) he]

end Selection

end Switching.Two.Paper
