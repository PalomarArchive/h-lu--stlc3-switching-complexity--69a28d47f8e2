module
public import MCSSStatementBase

public import PaperPrescribed

@[expose] public section

/-! Transfer of the reference time mesh to the horizontal mesh
used by the single-leg interpolation results. -/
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

variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}

theorem density_ceiling (hf : Density f) :
    ∃ P : ℝ, 0 < P ∧ ∀ t ∈ Icc (0:ℝ) 1, f t ≤ P := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.cont
  exact ⟨f t,hf.pos _ ht,fun _ hx => hm hx⟩

theorem width_bounds (hL : 0 < L) (hq : 0 < (q:ℝ)) (hu : 0 < m) (hv : 0 < P)
    (h₁ : μ/2 ≤ q*L^(gamma k i)) (h₂ : q*L^(gamma k i) ≤ 2*μ)
    (ht : 0 < t) (hb : m ≤ z) (hc : z ≤ P) (hd : |q*t*z-1| ≤ 1/2) :
    μ*m/4*(L*t) ≤ L*L^(gamma k i) ∧ L*L^(gamma k i) ≤ 4*μ*P*(L*t) := by
  have hl := Real.rpow_pos_of_pos hL (gamma k i)
  have hm := mul_le_mul_of_nonneg_left hb (mul_pos hq ht).le
  have hM := mul_le_mul_of_nonneg_left hc (mul_pos hq ht).le
  have ha : q*t*m ≤ 2 := by linarith only [hm,(abs_le.mp hd).2]
  have he : 1/2 ≤ q*t*P := by linarith only [hM,(abs_le.mp hd).1]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m*L*t by positivity),
      mul_le_mul_of_nonneg_right ha (mul_pos hL hl).le]
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ P*L*t by positivity),
    mul_le_mul_of_nonneg_right he (mul_pos hL hl).le]

def gridBound (i : Kind) (ν μ m P : ℝ) :=
  ((μ*m/4)^i.degree)⁻¹ + (8*μ*P/ν)^i.degree

theorem Run.sized (S : Run ν L h x y z) (hk : 4 ≤ k) (hm : 0 < m) (hp : 0 < P)
    (hμ : 0 < μ) (hh : μ*m/4*h ≤ L*L^(gamma k i))
    (hh' : L*L^(gamma k i) ≤ 4*μ*P*h) :
    Two.Grid i k (gridBound i ν μ m P) L (y-x) := by
  have hL := S.length.trans_le S.short
  have hv := S.active.1
  have hd := S.step
  have hw : μ*m/4*(y-x) ≤ L*L^(gamma k i) :=
    (mul_le_mul_of_nonneg_left S.front.le (by positivity)).trans hh
  have hw' : L*L^(gamma k i) ≤ 8*μ*P/ν*(y-x) := by
    refine hh'.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_left S.rise (show 0 ≤ μ*P by positivity)]
  have h₁ := pow_le_pow_left₀ (by positivity) hw i.degree
  have h₂ := pow_le_pow_left₀ (by positivity) hw' i.degree
  rw [grid_scale i hk hL,mul_pow] at h₁ h₂
  have h₃ := (le_inv_mul_iff₀ (by positivity : 0 < (μ*m/4)^i.degree)).mpr h₁
  unfold gridBound
  exact ⟨hd,h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)),h₂.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))⟩

def Sized (i : Kind) (k : ℕ) (B L : ℝ) (X : ℝ → ℝ) (O : ℝ) (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ j, j < n → Two.Grid i k B L (atNode X L O w (j+1)-atNode X L O w j)

theorem Mesh.sized (B₀ : Mesh X ψ f N s₀ Z C) (R₀ : Reference X g ψ c ν r K)
    (A : Data g H ψ k c ν ν₁ β d) (hf : Density f) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L in 𝓝[>] 0,
      Sized i k B L X 0 (Z L).n (Z L).l ∧ Sized i k B L X L (Z L).p (Z L).r := by
  obtain ⟨m,hm,hl⟩ := density_floor hf
  obtain ⟨P,hp,hu⟩ := density_ceiling hf
  have hv := R₀.active.1
  refine ⟨gridBound i ν μ m P,by unfold gridBound; positivity,?_⟩
  have hq : Tendsto (fun L : ℝ => C/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop B₀.counts
  filter_upwards [R₀.arc A,B₀.grids,B₀.counts.eventually (eventually_gt_atTop 0),
    hq.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    hN.eventually (Icc_mem_nhds (half_lt_self hμ) (show μ < 2*μ by linarith))]
    with L hL hg hn hc h₀
  have H₁ {a b O : ℝ} {n : ℕ} {w : ℕ → ℝ} (G : Grid f a b n w)
      (hr : Regular f C (N L) n w) (ho : O = 0 ∨ O = L) : Sized i k (gridBound i ν μ m P) L X O n w := by
    intro j hj
    have ht := left_mem_Icc.mpr (G.ordered j hj).le
    have hz := G.cell hj ht
    obtain ⟨ha,hb⟩ := width_bounds hL.pos hn hm hp h₀.1 h₀.2 (G.positive hj)
      (hl _ hz) (hu _ hz) ((hr j hj _ ht).trans hc)
    exact (G.run hL ho hj).sized A.order hm hp hμ ha hb
  exact ⟨H₁ hg.2.left hg.2.regL (Or.inl rfl),H₁ hg.2.right hg.2.regR (Or.inr rfl)⟩

end Switching.Two.Paper
