module
public import MCSSStatementBase

public import PaperSum

@[expose] public section

/-! Approximation of the profile and reciprocal density on each cell,
including cells incident to the jump. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f X ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {a b s L K m r ν t C c ε δ : ℝ}
  {n j q k : ℕ} {i : Kind} {Φ : Plane → ℝ}


def target (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : Plane := (tent ν t,1/f t)
def ordinate (q : ℕ) (w U : ℕ → ℝ) (L : ℝ) (j : ℕ) : Plane :=
  (|U j|/L,q*stepSize w j)

def Marks (X : ℝ → ℝ) (L s : ℝ) (n : ℕ) (w U : ℕ → ℝ) : Prop :=
  ∀ j, j < n → Sample X L s (L*mid w j) (U j)

theorem target_cont (hf : Density f) (ν : ℝ) : ContinuousOn (target ν f) (Icc 0 1) :=
  (cont_tent ν).continuousOn.prodMk
    (continuousOn_const.div hf.cont (fun _ h => (hf.pos _ h).ne'))

theorem tent_lip (hv : ν ∈ Ioo (0:ℝ) 1) (t u : ℝ) :
    |tent ν t-tent ν u| ≤ |t-u| := by
  rw [tent,tent,← mul_sub,abs_mul,abs_of_pos hv.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hv.2.le).trans ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by
    rw [show 1-t-(1-u) = -(t-u) by ring,abs_neg]))

theorem Regular.cell_estimates (H : Regular f C q n w) (G : Grid f a b n w)
    (hm : 0 < m) (hf : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hq : 0 < (q:ℝ))
    (hc : 0 < C) (hu : C/q ≤ 1) (hj : j < n) (ht : t ∈ Icc (w j) (w (j+1))) :
    stepSize w j ≤ (2/m)/q ∧ |q*stepSize w j-1/f t| ≤ (C/q)/m := by
  have h₀ := hf t (G.cell hj ht)
  have hp := hm.trans_le h₀
  have h₁ : |q*stepSize w j*f t-1| ≤ C/q := H j hj t ht
  have hd := G.positive hj
  constructor
  · rw [le_div_iff₀ hq,le_div_iff₀ hm,mul_comm (stepSize w j)]
    apply le_trans (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hq.le hd.le))
    linarith only [(abs_le.mp h₁).2,hu]
  calc
    _ = |q*stepSize w j*f t-1|/f t := by
      rw [← abs_of_pos hp,← abs_div,abs_of_pos hp]
      congr 1
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right h₁ hp.le).trans (div_le_div_of_nonneg_left (by positivity) hm h₀)

theorem Reference.cell_estimates {U : ℕ → ℝ} (R : Reference X g ψ c ν r K)
    (hL : 0 < L) (hl : L ≤ r) (hs : Join X ψ L s) (G : Grid f a b n w)
    (H : Regular f C q n w) (Hu : Marks X L s n w U)
    (hm : 0 < m) (hf : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hq : 0 < (q:ℝ))
    (hc : 0 < C) (hu : C/q ≤ 1) (hj : j < n) (ht : t ∈ Icc (w j) (w (j+1))) :
    ‖ordinate q w U L j-target ν f t‖ ≤
      max ((K+2*ν*(K/(c*ν^2)))*L+(2/m)/q) ((C/q)/m) := by
  obtain ⟨h₀,h₁⟩ := H.cell_estimates G hm hf hq hc hu hj ht
  have h₂ := G.inside hj
  have ht' : |mid w j-t| ≤ stepSize w j := by
    unfold stepSize
    rw [abs_le]
    constructor <;> linarith only [h₂.1,h₂.2,ht.1,ht.2]
  have h₃ := R.uniform hL hl hs (G.cell hj h₂) (Hu _ hj)
  rw [norm_prod_le_iff]
  refine ⟨?_,h₁.trans (le_max_right _ _)⟩
  apply (abs_sub_le (|U j|/L) (tent ν (mid w j)) (tent ν t)).trans
  exact (add_le_add h₃ ((tent_lip R.active _ _).trans (ht'.trans h₀))).trans
    (le_max_left _ _)

end Switching.Two.Paper
