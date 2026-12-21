module
public import MCSSStatementBase

public import PaperWindowCost

@[expose] public section

/-! Cost of a discarded piece. A fixed fraction adjoining one endpoint
stays away from zero. This also works for constant x and for arbitrarily
large negative slopes, and charges the entire discarded piece. -/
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

def Exposed (X : ℝ → ℝ) (δ L h : ℝ) := 2*δ*L ≤ max |X 0| |X h|

def Matching (g : ℝ → ℝ → ℝ) (ψ X : ℝ → ℝ) (ν ζ L h b : ℝ) :=
  ν/2 ≤ b ∧ ∃ s ∈ Icc 0 h, |velocity g ψ (X s)-b| ≤ ζ*L

def priceLost (c δ ζ : ℝ) := (c*δ*ζ/2)^2*(δ/2)^3/48

theorem priceLost_pos (hc : 0 < c) (hδ : 0 < δ) (hζ : 0 < ζ) :
    0 < priceLost c δ ζ := by unfold priceLost; positivity

namespace ArcData
variable (W : ArcData g ψ X E K L h b)
include W

theorem change (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) :
    |X t-X s| = |b| * |t-s| := by
  rw [W.active.ray_eq ht,W.active.ray_eq hs,add_sub_add_left_eq_sub,← mul_sub,abs_mul]

theorem displacement : |b| *h ≤ 2*L := by
  have hp := W.active.pos
  have hd := W.change (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le)
  rw [sub_zero,abs_of_pos hp] at hd
  rw [← hd]
  exact (abs_sub _ _).trans (by
    linarith only [W.x _ (left_mem_Icc.mpr hp.le), W.x _ (right_mem_Icc.mpr hp.le)])

theorem window (hδ : 0 < δ) (hd : δ < 1) (hx : Exposed X δ L h) :
    ∃ a t, 0 ≤ a ∧ a < t ∧ t ≤ h ∧ t-a = δ/2*h ∧
      ∀ s ∈ Icc a t, δ*L ≤ |X s| := by
  have hp := W.active.pos
  have he : δ/2*h ≤ h := mul_le_of_le_one_left hp.le (by linarith)
  have hh {s t : ℝ} (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h)
      (hx' : 2*δ*L ≤ |X t|) (h : |t-s| ≤ δ/2*h) : δ*L ≤ |X s| := by
    have hy := mul_le_mul_of_nonneg_left h (abs_nonneg b)
    rw [← W.change hs ht] at hy
    have hz := abs_sub_abs_le_abs_sub (X t) (X s)
    linarith only [hz,hy,hx',mul_le_mul_of_nonneg_left W.displacement hδ.le]
  rcases le_max_iff.mp hx with h₁|h₁
  · refine ⟨0,δ/2*h,le_rfl,by positivity,he,sub_zero _,?_⟩
    intro s hs
    apply hh (Icc_subset_Icc_right he hs) (left_mem_Icc.mpr hp.le) h₁
    rw [zero_sub,abs_neg,abs_of_nonneg hs.1]
    exact hs.2
  refine ⟨h-δ/2*h,h,sub_nonneg.mpr he,sub_lt_self _ (by positivity),le_rfl,by ring,?_⟩
  intro s hs
  apply hh (Icc_subset_Icc_left (sub_nonneg.mpr he) hs) (right_mem_Icc.mpr hp.le) h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith only [hs.1]

omit W in
theorem away (D₀ : Data g H ψ k c ν ν₁ β d) (K : ℝ) (hK : 0 < K) (ζ : ℝ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {X E h b}, ArcData g ψ X E K L h b →
      ¬ Matching g ψ X ν ζ L h b → ∀ t ∈ Icc 0 h,
        c*|X t| ≤ |deriv ψ (X t)| ∧ ζ*L ≤ |velocity g ψ (X t)-b| ∧
        weight (alongCoeff g ψ X E) t ∈ Icc (1/2:ℝ) 2 := by
  have hv := D₀.signs.2.1.1
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (D₀.local_speeds.and (D₀.active.1.continuousAt.eventually
      (lt_mem_nhds (show 3*ν/4 < velocity g ψ 0 by rw [D₀.active.2.1]; linarith))))
  filter_upwards [small_lt hR,small_mul (4*K) (by norm_num : (0:ℝ) < 1/2),
    small_mul 2 (show 0 < 1/K by positivity),small_mul ζ (show 0 < ν/4 by positivity)]
    with L h₀ h₁ h₂ h₃ X E h b A h' t ht
  obtain ⟨ss,hh⟩ := hb (mem_closedBall_zero_iff.mpr
    (show ‖X t‖ ≤ R from (A.x t ht).trans h₀.le))
  refine ⟨ss.2.2.2.1,?_,?_⟩
  · by_cases hu : ν/2 ≤ b
    · exact (lt_of_not_ge (fun hz => h' ⟨hu,t,ht,hz⟩)).le
    change 3*ν/4 < velocity g ψ (X t) at hh
    exact le_trans (by linarith only [hu,h₃,hh]) (le_abs_self _)
  have hf := abs_le.mp (A.factor_bound h₂.le ht)
  constructor <;> linarith only [hf,h₁]

omit W in
theorem discarded (D₀ : Data g H ψ k c ν ν₁ β d) (K : ℝ) (hK : 0 < K)
    (hδ : 0 < δ) (hd : δ < 1) (hζ : 0 < ζ) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {X E h b}, ArcData g ψ X E K L h b →
      Exposed X δ L h → ¬ Matching g ψ X ν ζ L h b →
      priceLost c δ ζ*L^4*h^3 ≤ ∫ t in (0:ℝ)..h, (E t)^2 := by
  have hc := D₀.signs.1
  filter_upwards [small_pos,away D₀ K hK ζ] with L hL hl X E h b A hx hn
  have h₁ := hl A hn
  obtain ⟨a,t,ha,hat,ht,hw,hx'⟩ := A.window hδ hd hx
  have h₂ := A.linear_abs ha hat ht (R := 2) (fun s hs => (h₁ s hs).2.2.2)
    (show 0 < c*δ*ζ/2*L^2 by positivity) (fun s hs => by
      obtain ⟨h₃,h₄,h₅⟩ := h₁ s (Icc_subset_Icc ha ht hs)
      rw [weightedRate,abs_mul,abs_mul,abs_of_pos (weight_pos _ _)]
      have h₆ := (mul_le_mul_of_nonneg_left (hx' s hs) hc.le).trans h₃
      rw [show c*δ*ζ/2*L^2=1/2*(c*(δ*L))*(ζ*L) by ring]
      exact mul_le_mul (mul_le_mul h₅.1 h₆ (by positivity) (weight_pos _ _).le) h₄
        (by positivity) (by have := weight_pos (alongCoeff g ψ X E) s; positivity))
  rw [hw] at h₂
  unfold priceLost
  linarith only [h₂]

end ArcData

end Selection

end Switching.Two.Paper
