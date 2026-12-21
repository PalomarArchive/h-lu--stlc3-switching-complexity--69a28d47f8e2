module
public import MCSSStatementBase

public import PaperSamples

@[expose] public section

/-! Two equal-mass subdivisions with the jump as a shared endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f X ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {a b s L K m r ν t C c ε δ : ℝ}
  {n j q k : ℕ} {i : Kind} {Φ : Plane → ℝ}


structure Partition where
  n : ℕ
  p : ℕ
  l : ℕ → ℝ
  r : ℕ → ℝ

namespace Partition

structure Valid (D : Partition) (f : ℝ → ℝ) (a : ℝ) (q : ℕ) (C : ℝ) : Prop where
  count : D.n + D.p = q
  left : Grid f 0 a D.n D.l
  right : Grid f a 1 D.p D.r
  roundingL : |(D.n:ℝ)-q*mass f a| ≤ 1
  roundingR : |(D.p:ℝ)-q*(1-mass f a)| ≤ 1
  regL : Regular f C q D.n D.l
  regR : Regular f C q D.p D.r

theorem of_rounded (h : Rounded f a q C) : ∃ D : Partition, D.Valid f a q C := by
  obtain ⟨n,p,l,r,hn,hl,hr,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨⟨n,p,l,r⟩,hn,hl,hr,h₁,h₂,h₃,h₄⟩

variable {D : Partition}

def leftMid (D : Partition) (X : ℝ → ℝ) (L : ℝ) (j : ℕ) :=
  X (L*mid D.l j)
def rightMid (D : Partition) (X : ℝ → ℝ) (L : ℝ) (j : ℕ) :=
  X (L*mid D.r j-L)
def sum (D : Partition) (X : ℝ → ℝ) (L : ℝ) (q : ℕ) (Φ : Plane → ℝ) :=
  quadrature D.l (Φ ∘ ordinate q D.l (D.leftMid X L) L) D.n+
  quadrature D.r (Φ ∘ ordinate q D.r (D.rightMid X L) L) D.p

theorem Valid.marks (H : D.Valid f (s/L) q C) (hL : 0 < L) (X : ℝ → ℝ) :
    Marks X L s D.n D.l (D.leftMid X L) ∧ Marks X L s D.p D.r (D.rightMid X L) := by
  constructor
  · intro j hj
    apply Or.inl
    refine ⟨?_,rfl⟩
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp ((H.left.inside hj).2.trans (H.left.in_arc _ hj).2)
  intro j hj
  apply Or.inr
  refine ⟨?_,rfl⟩
  rw [mul_comm]
  exact (div_le_iff₀ hL).mp ((H.right.in_arc _ hj.le).1.trans (H.right.inside hj).1)

theorem Valid.sum_bound (H : D.Valid f (s/L) q C) (R : Reference X g ψ c ν r K)
    (hL : 0 < L) (hl : L ≤ r) (hs : Join X ψ L s) (hf : Density f)
    (hm : 0 < m) (hv : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hq : 0 < (q:ℝ))
    (hc : 0 < C) (hu : C/q ≤ 1) (hΦ : Continuous Φ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Plane, ‖p-target ν f t‖ ≤ δ → |Φ p-Φ (target ν f t)| ≤ ε)
    (hd' : max ((K+2*ν*(K/(c*ν^2)))*L+(2/m)/q) ((C/q)/m) ≤ δ) :
    |D.sum X L q Φ - (∫ t in (0:ℝ)..1, Φ (target ν f t))| ≤ ε := by
  have ha : ContinuousOn (fun t => Φ (target ν f t)) (Icc 0 1) :=
    hΦ.comp_continuousOn (target_cont hf _)
  have h₁ := H.left.width.le
  have h₂ := H.right.width.le
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    ((ha.mono (Icc_subset_Icc le_rfl h₂)).intervalIntegrable_of_Icc (μ := volume) h₁)
    ((ha.mono (Icc_subset_Icc h₁ le_rfl)).intervalIntegrable_of_Icc h₂)
  obtain ⟨hl',hr'⟩ := H.marks hL X
  have hp {w U : ℕ → ℝ} {a b : ℝ} {n : ℕ} (G : Grid f a b n w) (hg : Regular f C q n w)
      (hU : Marks X L s n w U) :
      |quadrature w (Φ ∘ ordinate q w U L) n - (∫ t in a..b, Φ (target ν f t))| ≤ ε*(b-a) :=
    G.compare ha (fun j hj t ht => hd t (G.cell hj ht) _
      ((R.cell_estimates hL hl hs G hg hU hm hv hq hc hu hj ht).trans hd'))
  rw [sum,← h₃,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hp H.left H.regL hl') (hp H.right H.regR hr')).trans_eq
    (by ring))

end Partition

end Switching.Two.Paper
