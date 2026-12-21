module
public import MCSSStatementBase

public import PaperRaw
public import PaperPatch
public import AttainRound

@[expose] public section

/-! One interval of either reference arc. Time is measured in the
active clock. The origin of the right arc is shifted by L. -/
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


def stamp (L O : ℝ) (w : ℕ → ℝ) (j : ℕ) := L*w j-O
def span (L : ℝ) (w : ℕ → ℝ) (j : ℕ) := L*stepSize w j
def atNode (X : ℝ → ℝ) (L O : ℝ) (w : ℕ → ℝ) (j : ℕ) :=
  X (stamp L O w j)
def atMid (X : ℝ → ℝ) (L O : ℝ) (w : ℕ → ℝ) (j : ℕ) :=
  X (L*mid w j-O)

theorem stamp_next (L O : ℝ) (w : ℕ → ℝ) (j : ℕ) :
    stamp L O w (j+1) = stamp L O w j + span L w j := by
  unfold stamp span stepSize; ring

theorem mid_eq (X : ℝ → ℝ) (L O : ℝ) (w : ℕ → ℝ) (j : ℕ) :
    atMid X L O w j = X (stamp L O w j + span L w j/2) := by
  unfold atMid stamp span stepSize mid
  congr 1
  ring

structure Slice (L τ h : ℝ) : Prop where
  length : 0 < h
  first : -L ≤ τ
  last : τ+h ≤ L
  side : τ+h ≤ 0 ∨ 0 ≤ τ

theorem Grid.slice (A : Grid f a b n w) (hL : 0 < L) (ho : O = 0 ∨ O = L) (hj : j < n) :
    Slice L (stamp L O w j) (span L w j) := by
  have h₁ := mul_nonneg hL.le (A.lower.trans (A.in_arc _ hj.le).1)
  have h₂ := mul_le_of_le_one_right hL.le ((A.in_arc _ hj).2.trans A.upper)
  refine ⟨mul_pos hL (A.positive hj),?_,?_,?_⟩
  · unfold stamp
    rcases ho with rfl|rfl <;> linarith
  · rw [← stamp_next,stamp]
    rcases ho with rfl|rfl <;> linarith
  rw [← stamp_next,stamp,stamp]
  rcases ho with rfl|rfl
  · exact Or.inr (by linarith)
  exact Or.inl (by linarith)

theorem Slice.short (h₀ : Slice L τ h) : h ≤ L := by
  rcases h₀.side with h|h <;> linarith [h₀.first,h₀.last]
theorem Slice.inside (h₀ : Slice L τ h) (ht : t ∈ Icc 0 h) : |τ+t| ≤ L :=
  abs_le.mpr ⟨by linarith [h₀.first,ht.1],by linarith [h₀.last,ht.2]⟩

structure Arc (X : ℝ → ℝ) (ν L : ℝ) : Prop where
  pos : 0 < L
  speed : ν ∈ Ioo (0:ℝ) 1
  origin : X 0 = 0
  increasing : ∀ a b : ℝ, |a| ≤ L → |b| ≤ L → a ≤ b →
    ν/2*(b-a) ≤ X b-X a ∧ X b-X a ≤ (1-(1-ν)/2)*(b-a)

theorem Reference.arc (R : Reference X g ψ c ν r K) (A : Data g H ψ k c ν ν₁ β d) :
    ∀ᶠ L in 𝓝[>] 0, Arc X ν L := by
  have ht : Tendsto X (𝓝 0) (𝓝 0) := by
    simpa only [R.zero] using (R.dx 0 (by simpa using R.radius.le)).continuousAt.tendsto
  have hv : Tendsto (velocity g ψ ∘ X) (𝓝 0) (𝓝 ν) :=
    (show Tendsto (velocity g ψ) (𝓝 0) (𝓝 ν) by
      simpa only [A.active.2.1] using A.active.1.continuousAt.tendsto).comp ht
  obtain ⟨d,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hv.eventually (Icc_mem_nhds (half_lt_self R.active.1)
      (show ν < 1-(1-ν)/2 by linarith [R.active.2])))
  filter_upwards [small_pos,small_lt hd,small_lt R.radius] with L hL hl hr
  refine ⟨hL,R.active,R.zero,?_⟩
  intro a b ha hc hab
  have hi (t : ℝ) (ht : t ∈ Icc a b) : |t| ≤ L :=
    abs_le.mpr ⟨(abs_le.mp ha).1.trans ht.1,ht.2.trans (abs_le.mp hc).2⟩
  have hx (t : ℝ) (ht : t ∈ Icc a b) := R.dx t ((hi t ht).trans hr.le)
  have hh (t : ℝ) (ht : t ∈ Ioo a b) :=
    hb (mem_closedBall_zero_iff.mpr (show ‖t‖ ≤ d from (hi t (Ioo_subset_Icc_self ht)).trans hl.le))
  have hcont : ContinuousOn X (Icc a b) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  exact ⟨mvtLower hab hcont (fun t ht => hx _ (Ioo_subset_Icc_self ht)) (fun t ht => (hh t ht).1),
    mvtUpper hab hcont (fun t ht => hx _ (Ioo_subset_Icc_self ht)) (fun t ht => (hh t ht).2)⟩


theorem Arc.forward (A : Arc X ν L) (ha : |a| ≤ L) (hb : |b| ≤ L) (hab : a ≤ b) :
    0 ≤ X b-X a ∧ X b-X a ≤ b-a := by
  obtain ⟨h₁,h₂⟩ := A.increasing _ _ ha hb hab
  exact ⟨(mul_nonneg (half_pos A.speed.1).le (sub_nonneg.mpr hab)).trans h₁,
    h₂.trans (mul_le_of_le_one_left (sub_nonneg.mpr hab) (by linarith [A.speed.2]))⟩

theorem Arc.bound (A : Arc X ν L) (ht : |t| ≤ L) : |X t| ≤ L := by
  have h₀ : |(0:ℝ)| ≤ L := by simpa using A.pos.le
  rw [abs_le]
  rcases le_total t 0 with h|h
  · have hh := A.forward ht h₀ h
    rw [A.origin] at hh
    constructor <;> linarith [(abs_le.mp ht).1,A.pos]
  have hh := A.forward h₀ ht h
  rw [A.origin] at hh
  constructor <;> linarith [(abs_le.mp ht).2,A.pos]

structure Run (ν L h x y z : ℝ) : Prop where
  active : ν ∈ Ioo (0:ℝ) 1
  length : 0 < h
  short : h ≤ L
  rise : ν/2*h ≤ y-x
  slower : y-x ≤ (1-(1-ν)/2)*h
  segment : Cell L (y-x) x
  center : z ∈ Icc x y

theorem Arc.run (A : Arc X ν L) (h₀ : Slice L τ h) :
    Run ν L h (X τ) (X (τ+h)) (X (τ+h/2)) := by
  have hh := h₀.length
  have h₁ : |τ| ≤ L := abs_le.mpr ⟨h₀.first,by linarith [h₀.last]⟩
  have h₂ : |τ+h| ≤ L := h₀.inside (right_mem_Icc.mpr hh.le)
  have h₃ := h₀.inside (show h/2 ∈ Icc 0 h from ⟨(half_pos hh).le,half_le_self hh.le⟩)
  have h₄ := A.increasing _ _ h₁ h₂ (by linarith)
  rw [add_sub_cancel_left] at h₄
  refine ⟨A.speed,hh,h₀.short,h₄.1,h₄.2,?_,?_⟩
  · refine ⟨(mul_pos (half_pos A.speed.1) hh).trans_le h₄.1,A.bound h₁,?_,?_⟩
    · rw [add_sub_cancel]; exact A.bound h₂
    rw [add_sub_cancel]
    have hz : |(0:ℝ)| ≤ L := by simpa using A.pos.le
    rcases h₀.side with h|h
    · exact Or.inl ((sub_nonneg.mp (A.forward h₂ hz h).1).trans_eq A.origin)
    exact Or.inr (A.origin.symm.trans_le (sub_nonneg.mp (A.forward hz h₁ h).1))
  exact ⟨sub_nonneg.mp (A.forward h₁ h₃ (by linarith)).1,
    sub_nonneg.mp (A.forward h₃ h₂ (by linarith)).1⟩

theorem Grid.run (G : Grid f a b n w) (A : Arc X ν L) (ho : O = 0 ∨ O = L) (hj : j < n) :
    Run ν L (span L w j) (atNode X L O w j) (atNode X L O w (j+1)) (atMid X L O w j) := by
  rw [atNode,atNode,stamp_next,mid_eq]
  exact A.run (G.slice A.pos ho hj)

namespace Run
variable (S : Run ν L h x y z)
include S
theorem low : |x| ≤ L := S.segment.low
theorem high : |y| ≤ L := by simpa using S.segment.high
theorem bound : |z| ≤ L :=
  abs_le.mpr ⟨(abs_le.mp S.low).1.trans S.center.1,S.center.2.trans (abs_le.mp S.high).2⟩
theorem step : 0 < y-x := S.segment.step
theorem front : y-x < h := S.slower.trans_lt (mul_lt_of_lt_one_left S.length
  (by linarith [S.active.2]))
theorem nearby (ht : t ∈ Icc x y) : |t-z| ≤ h :=
  abs_le.mpr ⟨by linarith [S.center.2,ht.1,S.front],by linarith [S.center.1,ht.2,S.front]⟩
end Run

end Switching.Two.Paper
