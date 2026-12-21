import PaperBlowup
import PaperFixedTail

/-! Lemma 2.2 with the unscaled depth, little-o data and physical times. Taking half the margin also works for the closed target ball. -/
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

def Lemma22 (F : Pair) (ξ : State → State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℝ, η =o[𝓝[>] (0:ℝ)] (fun B => B ^ (2/5:ℝ)) →
    ∀ᶠ B in 𝓝[>] (0:ℝ), ∀ p : State,
      p.1^2 + p.2.1^2 + p.2.2^2 ≤ ((1-ε)*B)^2 →
      ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧ t+u+v ≤ C*B^(1/5:ℝ) ∧
        Physical.Path F [(true,t),(false,u),(true,v)] (ξ (0,η B,-B)) p

theorem ClosingLaw.depth (hc : ClosingLaw F ξ) (hf : ∀ j, Continuous (F j)) :
    Lemma22 F ξ := by
  intro ε hε hε'
  obtain ⟨Q,C,hQ,hC,ht⟩ := hc (ε/2) (half_pos hε) ((half_lt_self hε).trans hε')
  refine ⟨C,hC,?_⟩
  intro η hη
  have hσ : Tendsto (fun B : ℝ => B^(1/5:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun _ h => Real.rpow_pos_of_pos h _⟩
    have h := (Real.continuous_rpow_const (show (0:ℝ) ≤ 1/5 by norm_num)).tendsto 0
    rw [Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [small_pos,hσ.eventually ht,hη.def hQ] with B hB h hη' p hp
  have h₂ : (B^(1/5:ℝ))^2 = B^(2/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hB.le]; norm_num
  have h₅ : (B^(1/5:ℝ))^5 = B := by
    rw [← Real.rpow_mul_natCast hB.le]; norm_num
  have hy : |η B| ≤ Q*(B^(1/5:ℝ))^2 := by
    rwa [h₂,← Real.norm_eq_abs,← Real.norm_of_nonneg (Real.rpow_nonneg hB.le _)]
  have hm : p ∈ euclidean ((1-ε/2)*(B^(1/5:ℝ))^5) := by
    rw [h₅]
    apply hp.trans_lt
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (sub_lt_sub_left (half_lt_self hε) 1) hB)
      (mul_nonneg (sub_nonneg.mpr hε'.le) hB.le) (by decide)
  obtain ⟨w,hl,hw⟩ := h _ hy p hm
  obtain ⟨t,u,v,ht,hu,hv,hp',he⟩ := tail_path (jP := true) (jM := false)
    (Physical.discrete F) hf rfl rfl (fun h => h) w hl
  rw [h₅] at hp'
  exact ⟨t,u,v,ht,hu,hv,he.trans_le hw,hp'⟩

theorem affine_close : Lemma22 Affine.fields Affine.Flow.back :=
  Blowup.affine.original.depth fun j =>
    continuous_iff_continuousAt.mpr fun p => (Affine.analytic j p).continuousAt

theorem quadratic_close : Lemma22 Quadratic.fields Quad.shift.back :=
  Blowup.quadratic.original.depth fun j =>
    continuous_iff_continuousAt.mpr fun p => (Quadratic.analytic j p).continuousAt

theorem family_close (k : ℕ) (hk : 4 ≤ k) : Lemma22 (Family.fields k) id :=
  (Blowup.family k hk).original.depth fun j =>
    continuous_iff_continuousAt.mpr fun p => (Family.analytic k j p).continuousAt

end Switching.Two.Paper
