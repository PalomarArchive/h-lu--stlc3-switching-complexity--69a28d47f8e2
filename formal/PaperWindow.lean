module
public import MCSSStatementBase

public import PaperRateBounds

@[expose] public section

/-! Local coordinates on a signed reference arc, and the family of
trial lines obtained by varying the duration of the preliminary fall. -/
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
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}


def retreat (X : ℝ → ℝ) (τ h : ℝ) := h-(X (τ+h)-X τ)
def riseX (X : ℝ → ℝ) (τ α t : ℝ) := X τ-α+t
def offset (X : ℝ → ℝ) (τ α t : ℝ) := riseX X τ α t-X (τ+t)

structure Window (X ψ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (ν C L τ h : ℝ) : Prop where
  run : Run ν L h (X τ) (X (τ+h)) (X (τ+h/2))
  abscissa : ∀ t ∈ Icc 0 h, X (τ+t) ∈ Icc (X τ) (X (τ+h))
  ordinate : ∀ t ∈ Icc 0 h, |ψ (X (τ+t))| ≤ L
  slope : ∀ t ∈ Icc 0 h, X (τ+t)-X τ ≤ t
  linear : ∀ t ∈ Icc 0 h, |X (τ+t)-X τ-ν*t| ≤ C*L*h
  dy : ∀ t ∈ Icc 0 h,
    HasDerivAt (fun t => ψ (X (τ+t))) (g (X (τ+t)) (ψ (X (τ+t)))) t

theorem Reference.window (R₀ : Reference X g ψ c ν r K)
    (B₀ : CurveBounds g ψ c ν C r₀) (hL : L ≤ r) (hl : L ≤ r₀)
    (A₀ : Arc X ν L) (hs : Slice L τ h) : Window X ψ g ν C L τ h := by
  have h₀ : |τ| ≤ L := by simpa using hs.inside (left_mem_Icc.mpr hs.length.le)
  have h₁ : |τ+h| ≤ L := hs.inside (right_mem_Icc.mpr hs.length.le)
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 h) := A₀.forward h₀ (hs.inside ht) (by linarith [ht.1])
  have h₃ (t : ℝ) (ht : t ∈ Icc 0 h) := A₀.bound (hs.inside ht)
  refine ⟨A₀.run hs,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨sub_nonneg.mp (h₂ t ht).1,sub_nonneg.mp
      (A₀.forward (hs.inside ht) h₁ (by linarith [ht.2])).1⟩
  · intro t ht
    exact (B₀.flat _ ((h₃ t ht).trans hl)).trans (h₃ t ht)
  · intro t ht
    simpa using (h₂ t ht).2
  · intro t ht
    have hp := zero_le_one.trans B₀.constant
    have hd (s : ℝ) (hs' : s ∈ Icc 0 t) :
        HasDerivAt (fun s => X (τ+s)-ν*s) (velocity g ψ (X (τ+s))-ν) s := by
      have hv := (R₀.dx _ ((hs.inside (Icc_subset_Icc_right ht.2 hs')).trans hL)).comp_const_add τ s
      simpa only [mul_one] using hv.fun_sub ((hasDerivAt_id' s).const_mul ν)
    have hh (s : ℝ) (hs' : s ∈ Ioo 0 t) : |velocity g ψ (X (τ+s))-ν| ≤ C*L := by
      have hw := h₃ s (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs'))
      exact (B₀.rate _ (hw.trans hl)).trans (mul_le_mul_of_nonneg_left hw hp)
    have hw := mvtAbs ht.1 (fun s h => (hd s h).continuousAt.continuousWithinAt)
      (fun s h => hd s (Ioo_subset_Icc_self h)) hh
    simp only [add_zero,mul_zero,sub_zero] at hw
    rw [sub_right_comm]
    exact hw.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hp A₀.pos.le))
  intro t ht
  exact (R₀.dy (τ+t) ((hs.inside ht).trans hL)).comp_const_add τ t

namespace Window
variable (T : Window X ψ g ν C L τ h)
include T

theorem width : 0 < retreat X τ h ∧ retreat X τ h < h :=
  ⟨sub_pos.mpr T.run.front,sub_lt_self _ T.run.step⟩

theorem ref_bound (ht : t ∈ Icc 0 h) : |X (τ+t)| ≤ L :=
  abs_le.mpr ⟨(abs_le.mp T.run.low).1.trans (T.abscissa _ ht).1,
    (T.abscissa _ ht).2.trans (abs_le.mp T.run.high).2⟩

theorem close (ha : α ∈ Icc 0 (retreat X τ h)) (ht : t ∈ Icc 0 h) :
    |offset X τ α t| ≤ h := by
  unfold offset riseX
  have hh := ha.2.trans T.width.2.le
  exact abs_le.mpr ⟨by linarith only [T.slope t ht,hh],
    by linarith only [ha.1,ht.2,(T.abscissa t ht).1]⟩

theorem line (ha : α ∈ Icc 0 (retreat X τ h)) (ht : t ∈ Icc 0 h) :
    |riseX X τ α t| ≤ 2*L := by
  have hh := abs_sub_le (riseX X τ α t) (X (τ+t)) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (by
    rw [← offset]
    linarith only [T.close ha ht,T.ref_bound ht,T.run.short])

theorem sample (ha : α ∈ Icc 0 (retreat X τ h)) (ht : t ∈ Icc 0 h) :
    |riseX X τ α t-X (τ+h/2)| ≤ 2*h :=
  (abs_sub_le _ (X (τ+t)) _).trans ((add_le_add (T.close ha ht)
    (T.run.nearby (T.abscissa t ht))).trans_eq (by ring))

theorem expand (α : ℝ) (ht : t ∈ Icc 0 h) :
    |offset X τ α t-((1-ν)*t-α)| ≤ C*L*h := by
  have he : offset X τ α t-((1-ν)*t-α) = -(X (τ+t)-X τ-ν*t) := by unfold offset riseX; ring
  rw [he,abs_neg]
  exact T.linear _ ht

end Window

end Switching.Two.Paper
