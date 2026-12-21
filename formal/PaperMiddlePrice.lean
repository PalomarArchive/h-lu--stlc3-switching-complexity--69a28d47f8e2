module
public import MCSSStatementBase

public import PaperRetained

@[expose] public section

/-! Preserve the factors 1/12 and 1/720 after removing the
integrating factor on every selected piece, simultaneously. -/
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


theorem ArcData.fit (W : ArcData g ψ X E K L h b)
    (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ R)
    (hs : Profile.SignedBelow 0 h σ B (term i g ψ X E b)) :
    B^2*h^i.j/divisor i ≤ R^2*(∫ t in (0:ℝ)..h, (E t)^2) := by
  cases i with
  | ends =>
    have hh := W.linear le_rfl W.active.pos le_rfl hw hs
    rw [sub_zero] at hh
    exact hh
  | interval => exact W.quadratic hw hs

theorem ArcData.relative_cost (W : ArcData g ψ X E K L h b) (hθ : 0 < θ) (ht : θ < 1)
    (hw : ∀ t ∈ Icc 0 h, weight (alongCoeff g ψ X E) t ≤ 1+θ)
    (h₀ : ∀ t ∈ Icc 0 h, |term i g ψ X E b t-x| ≤ θ*|x|) :
    (1-4*θ)*(x^2*h^i.j/divisor i) ≤ ∫ t in (0:ℝ)..h, (E t)^2 := by
  have hs : Profile.SignedBelow 0 h (orient x) ((1-θ)*|x|) (term i g ψ X E b) := by
    refine ⟨orient_abs _,mul_nonneg (sub_nonneg.mpr ht.le) (abs_nonneg _),?_⟩
    intro t ht'
    have hi := orient_near x (term i g ψ X E b t)
    linarith only [hi,h₀ t (Ioo_subset_Icc_self ht')]
  have hf := W.fit hw hs
  have h₁ : (1+θ)^2*(1-4*θ) ≤ (1-θ)^2 := by
    linarith only [sq_nonneg θ,show 0 ≤ θ^3 by positivity]
  have h₂ : 0 ≤ x^2*h^i.j/divisor i := by have := divisor_pos i; have := W.active.pos; positivity
  rw [mul_pow,sq_abs] at hf
  apply le_of_mul_le_mul_left _ (show 0 < (1+θ)^2 by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ h₂).trans (by
    rw [← mul_div_assoc,← mul_assoc]; exact hf)

def mass (i : Kind) (L : ℝ) (v : Leg G u a₀ b₀) :=
  length v*(|middle v|/L)^i.α

theorem mass_eq (i : Kind) (hL : 0 < L) (v : Leg G u a₀ b₀) :
    L^2*mass i L v^i.j = (middle v)^2*(length v)^i.j := by
  rw [mass,mul_pow,i.moment_pow (div_nonneg (abs_nonneg _) hL.le),div_pow,sq_abs]
  field_simp

theorem unweight (i : Kind) (hβ : 0 < β) (hL : 0 < L)
    (hp : 0 < wt u)
    (hv : (1-4*θ)*((lead c ν ν₁ i*middle v₀)^2*length v₀^i.j/divisor i) ≤
      ∫ t in (0:ℝ)..length v₀, (legE v₀ t)^2) :
    ((1-4*θ)*price c ν ν₁ β i/β*L^2)*mass i L v₀^i.j ≤ energy v₀ := by
  rw [integral hp] at hv
  rw [mul_assoc,mass_eq i hL,price_eq]
  exact (show _ = (1-4*θ)*((lead c ν ν₁ i*middle v₀)^2*length v₀^i.j/divisor i) by
    have := divisor_pos i
    field_simp).le.trans hv

theorem Setup.leg_cost (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D : ℝ) (hδ : 0 < δ) (he : 0 < ε) (he' : ε < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {u a b} {v : Leg G u a b},
      Short J₀ D r L v → 0 < wt u → Kept i g ψ ν δ ζ L v →
      ((1-ε)*price c ν ν₁ β i/β*L^2)*mass i L v^i.j ≤ energy v := by
  let θ := ε/4
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := by unfold θ; linarith
  have hK := P₀.positive
  have h₁ := abs_pos.mpr (lead_ne D₀ i)
  obtain ⟨ζ,hζ,h⟩ := P₀.midpoint D₀ i D hδ (show 0 < θ*|lead c ν ν₁ i| *δ by positivity)
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [h,small_mul (4*K) ht,small_mul 2 (show 0 < 1/K by positivity)]
    with L hl h₂ h₃ u a b v V hp hx
  obtain ⟨hm,hh⟩ := hl V hp hx
  have W := P₀.arc V hp
  have hw (t : ℝ) (ht : t ∈ Icc 0 (length v)) :
      weight (alongCoeff g ψ (legX v) (legE v)) t ≤ 1+θ := by
    linarith only [(abs_le.mp (W.factor_bound h₃.le ht)).2,h₂]
  have h₄ : 0 < L := by linarith only [V.time,v.pos]
  rw [show ε=4*θ by unfold θ; ring]
  apply unweight i D₀.signs.2.2.2.1 h₄ hp
  apply W.relative_cost ht ht' hw
  intro t ht
  rw [abs_mul]
  apply (hh t ht).2.2.trans
  linarith only [mul_le_mul_of_nonneg_left hm (mul_pos (show 0 < θ from by unfold θ; positivity) h₁).le]

open scoped Classical

def retained (i : Kind) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (ν δ ζ L : ℝ) : Score G :=
  fun {_ _ _} v => if Kept i g ψ ν δ ζ L v then mass i L v else 0

theorem Setup.aggregate (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (i : Kind) (D : ℝ) (hδ : 0 < δ) (he : 0 < ε) (he' : ε < 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G i.allows a b}, Word J₀ D r L w →
      0 ≤ total (retained i g ψ ν δ ζ L) w ∧
      (1-ε)*price c ν ν₁ β i*L^2*(total (retained i g ψ ν δ ζ L) w)^i.j ≤
        (w.liveCount:ℝ)^i.power*(β*w.energy) := by
  obtain ⟨ζ,hζ,h⟩ := P₀.leg_cost D₀ i D hδ he he'
  have hβ := D₀.signs.2.2.2.1
  have hc : 0 ≤ price c ν ν₁ β i := by
    rw [price_eq]
    have := divisor_pos i
    positivity
  have h₁ := sub_pos.mpr he'
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [small_pos,h] with L hL hl a b w W
  have h₂ : Word.Charge J₀ i.allows D r L ((1-ε)*price c ν ν₁ β i/β*L^2) i
      (retained i g ψ ν δ ζ L) := by
    constructor
    intro a b u v hu V
    have hp := (wt_mem V.input).1
    have h₃ : 0 ≤ energy v := mul_nonneg hp v.en_nonneg
    unfold retained
    split
    next hx =>
      have hz (h : wt u = 0) : mass i L v = 0 := by simp [mass,length,h]
      refine ⟨mul_nonneg (mul_nonneg hp v.pos.le) (Real.rpow_nonneg (by positivity) _),hz,?_⟩
      rcases hp.eq_or_lt with h₄|h₄
      · rw [hz h₄.symm,zero_pow (show i.j ≠ 0 by unfold Kind.j; omega),mul_zero]
        exact h₃
      exact hl V h₄ hx
    rw [zero_pow (show i.j ≠ 0 by unfold Kind.j; omega),mul_zero]
    exact ⟨le_rfl,fun _ => rfl,h₃⟩
  obtain ⟨h₃,h₄⟩ := W.holder (by positivity) h₂
  refine ⟨h₃,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hβ] at h₄
  exact h₄.trans_eq (by ring)

end Selection

end Switching.Two.Paper
