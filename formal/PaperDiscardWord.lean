module
public import MCSSStatementBase

public import PaperSelectSum

@[expose] public section

/-! Discarded active duration. The estimates are on the actual whole
pieces so no refinement alters the original count q. -/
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


open scoped Classical

def lost (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (ν δ ζ L : ℝ) : Score G :=
  fun {u _ _} v => if Exposed (legX v) δ L (length v) ∧
    ¬ Matching g ψ (legX v) ν ζ L (length v) (activeSlope u) then length v else 0

theorem Setup.lost_charge (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (D : ℝ) (α₀ : Alphabet) (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) :
    ∀ᶠ L in 𝓝[>] 0, Word.Charge J₀ α₀ D r L (priceLost c δ ζ*L^4) .ends
      (lost g ψ ν δ ζ L) := by
  filter_upwards [ArcData.discarded D₀ K P₀.positive hδ hd hζ] with L hl
  constructor
  intro a b u v _ hv
  have hp := (wt_mem hv.input).1
  have hh : 0 ≤ length v := mul_nonneg hp v.pos.le
  have he : 0 ≤ energy v := mul_nonneg hp v.en_nonneg
  unfold lost
  split
  next hx =>
    have hz (hu : wt u = 0) : length v = 0 := by simp [length,hu]
    refine ⟨hh,hz,?_⟩
    rcases hp.eq_or_lt with hu|hu
    · rw [hz hu.symm,zero_pow (by decide : Kind.ends.j ≠ 0),mul_zero]
      exact he
    have h₁ := hl (P₀.arc hv hu) hx.1 hx.2
    rw [integral hu] at h₁
    exact h₁
  rw [zero_pow (by decide : Kind.ends.j ≠ 0),mul_zero]
  exact ⟨le_rfl,fun _ => rfl,he⟩

theorem Setup.discarded (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (D : ℝ) (α₀ : Alphabet) (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G α₀ a b}, Word J₀ D r L w →
      0 ≤ total (lost g ψ ν δ ζ L) w ∧
      priceLost c δ ζ*L^4*(total (lost g ψ ν δ ζ L) w)^3 ≤ (w.liveCount:ℝ)^2*w.energy := by
  have hp := priceLost_pos D₀.signs.1 hδ hζ
  filter_upwards [P₀.lost_charge D₀ D α₀ hδ hd hζ] with L hl a b w W
  exact W.holder (by positivity) hl

theorem root_bound (hk : 4 ≤ k) (hL : 0 < L) (hD : 0 < D)
    (hy : 0 ≤ y) (hc : y*L^(gamma k .interval) ≤ B)
    (he : x ≤ D*L^(2*k+1)) (ha : P*L^4*z^3 ≤ y^2*x) :
    P*z^3 ≤ B^2*D*L^k := by
  have h₁ : y^2*L^(k-3) ≤ B^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ y*L^(gamma k .interval) by positivity) hc 2
    rw [gamma_pc hk,mul_pow,← Real.rpow_mul_natCast hL.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
      ← (show ((3:ℕ):ℝ) = 3 by norm_num),← Nat.cast_sub (by omega : 3 ≤ k),Real.rpow_natCast] at h
    exact h
  apply le_of_mul_le_mul_right _ (pow_pos hL 4)
  have h₂ := (mul_le_mul_of_nonneg_left he (sq_nonneg y))
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ D*L^k*L^4 by positivity)
  rw [show 2*k+1=k-3+k+4 by omega,pow_add,pow_add] at h₂
  linarith only [h₂,h₃,ha]

theorem Setup.length_rate (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (hD : 0 < D) (hB : 0 < B) (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G Kind.interval.allows a b},
      Word J₀ D r L w → (w.liveCount:ℝ)*L^(gamma k .interval) ≤ B →
      0 ≤ total (lost g ψ ν δ ζ L) w ∧ total (lost g ψ ν δ ζ L) w ≤ C₀*L^((k:ℝ)/3) := by
  have hp := priceLost_pos D₀.signs.1 hδ hζ
  let Q := B^2*D/priceLost c δ ζ
  have hQ : 0 < Q := by unfold Q; positivity
  let C₀ := Q^(((3:ℕ):ℝ)⁻¹)
  have hr : C₀^3 = Q := Real.rpow_inv_natCast_pow hQ.le (by decide)
  have hc : 0 < C₀ := Real.rpow_pos_of_pos hQ _
  refine ⟨C₀,hc,?_⟩
  filter_upwards [P₀.discarded D₀ D Kind.interval.allows hδ hd hζ,small_pos]
    with L hl hL a b w W hw
  obtain ⟨h₁,h₂⟩ := hl W
  have hh := root_bound J₀.order hL hD (Nat.cast_nonneg _) hw W.paid h₂
  refine ⟨h₁,(pow_le_pow_iff_left₀ h₁ (by positivity) (by decide : (3:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow,hr,← Real.rpow_mul_natCast hL.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0),
    Real.rpow_natCast]
  unfold Q
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [hh]

theorem Setup.negligible (P₀ : Setup J₀ g ψ K r) (D₀ : Data g H ψ k c ν ν₁ β d)
    (hD : 0 < D) (B : ℝ) (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {a b} {w : Trip G Kind.interval.allows a b},
      Word J₀ D r L w → (w.liveCount:ℝ)*L^(gamma k .interval) ≤ B →
      total (lost g ψ ν δ ζ L) w ≤ η*L := by
  have hp := priceLost_pos D₀.signs.1 hδ hζ
  have hk := J₀.order
  filter_upwards [P₀.discarded D₀ D Kind.interval.allows hδ hd hζ,small_pos,
    small_pow (B^2*D) (show 0 < priceLost c δ ζ*η^3 by positivity) (by omega : 3 < k)]
    with L hl hL hs a b w W hw
  obtain ⟨h₁,h₂⟩ := hl W
  have hh := root_bound J₀.order hL hD (Nat.cast_nonneg _) hw W.paid h₂
  apply (pow_le_pow_iff_left₀ h₁ (mul_pos hη hL).le (by decide : (3:ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_left _ hp
  rw [mul_pow]
  linarith only [hs,hh]

end Selection

end Switching.Two.Paper
