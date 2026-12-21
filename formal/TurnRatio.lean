module
public import MCSSStatementBase

public import FixedModel
public import PaperTent

@[expose] public section

/-! Uniform limiting coordinate in the numerical mesh, for either one-sided value of the turning point. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

lemma ratio_bound {w : ℝ} (hν : 0 < ν) (he : 0 < ε) (ht : t ∈ Icc 0 1)
    (hx : |x-tent ν t| < min (ν/16) (ε*ν/16))
    (hw : |w-ν/2| < 2*min (ν/16) (ε*ν/16)) :
    |x/w - 2*min t (1-t)| < ε := by
  have hw' := abs_lt.mp hw
  have h₁ := min_le_left (ν/16) (ε*ν/16)
  have h₂ := min_le_right (ν/16) (ε*ν/16)
  have hp : ν/4 < w := by linarith only [hw'.1,hν,h₁]
  have hq : 0 < w := by linarith
  have h₃ := min_le_left t (1-t)
  have h₄ := min_le_right t (1-t)
  have h₅ := le_min ht.1 (sub_nonneg.mpr ht.2)
  have ha : |tent ν t - 2*min t (1-t)*w| ≤ |w-ν/2| := by
    rw [show tent ν t - 2*min t (1-t)*w = 2*min t (1-t)*(ν/2-w) by unfold tent; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*min t (1-t)), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h₃,h₄])
  rw [div_sub' hq.ne',abs_div,abs_of_pos hq,div_lt_iff₀ hq]
  apply (abs_sub_le x (tent ν t) _).trans_lt
  rw [mul_comm w]
  linarith only [hx,ha,hw,h₂,mul_lt_mul_of_pos_left hp he,mul_pos he hν]

theorem Data.turn_ratio (D : Data g H ψ k c ν ν₁ β d) :
    ∃ X r K, Reference X g ψ c ν r K ∧ ∃ s₀ : ℝ → ℝ,
      (∀ᶠ L in 𝓝[>] 0, Join X ψ L (s₀ L)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] 0, ∀ t ∈ Icc 0 1,
        ∀ x, Sample X L (s₀ L) (L*t) x → ∀ w, Sample X L (s₀ L) (s₀ L) w →
          abs (|x|/|w|-2*min t (1-t)) < ε := by
  obtain ⟨X,r,K,R,s₀,hs,hs',hh⟩ := D.tent_limit
  refine ⟨X,r,K,R,s₀,hs.mono fun _ h => h.1,?_⟩
  intro ε he
  have hν := R.active.1
  let δ := min (ν/16) (ε*ν/16)
  have hd : 0 < δ := by unfold δ; positivity
  have hh' := ((cont_tent ν).tendsto _).comp hs'
  rw [show tent ν (1/2) = ν/2 by norm_num [tent]; ring] at hh'
  filter_upwards [small_pos,hs,hh δ hd,(Metric.tendsto_nhds.mp hh') δ hd]
    with L hL hl hu hv t ht x hx w hw
  rw [Real.dist_eq,Function.comp_apply] at hv
  have hp : s₀ L/L ∈ Icc 0 1 :=
    ⟨(div_pos hl.1.inside.1 hL).le,(div_le_one hL).mpr hl.1.inside.2.le⟩
  have hm := hu _ hp w (by rw [mul_div_cancel₀ _ hL.ne']; exact hw)
  have hb : abs (|w|/L-ν/2) < 2*δ := by
    apply (abs_sub_le _ (tent ν (s₀ L/L)) _).trans_lt
    linarith only [hm,hv]
  rw [← div_div_div_cancel_right₀ hL.ne' (a := |x|) (b := |w|)]
  exact ratio_bound hν he ht (hu _ ht x hx) hb

end Switching.Two.Paper
