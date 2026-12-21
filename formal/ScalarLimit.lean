module
public import MCSSStatementBase

public import ScalarReturn

@[expose] public section

/-! Two integral limits imply a genuine endpoint limit on the same
positive-duration controls, as well as a uniform transverse estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}


theorem Key.lift_limits (hk : Key F k β d) (J : Shape F k) (hβ : 0 < β)
    (W : ℝ → Trip (scalar F) i.allows 0 0)
    (hw : ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ (W L).time ≤ 4*L)
    (ha : Tendsto (fun L => (W L).amplitude k/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)))
    (he : Tendsto (fun L => β*(W L).energy/L^(2*k+1)) (𝓝[>] 0) (𝓝 E)) :
    ∃ (V : ℝ → ReturnWord F i) (M : ℝ), 0 < M ∧
      (∀ᶠ L in 𝓝[>] 0, RealCopy (W L) (V L) ∧ |(V L).e| ≤ M*L^(2*k+2)) ∧
      Tendsto (fun L => (V L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k)) := by
  have chooseV (L : ℝ) : ∃ v : ReturnWord F i,
      (∃ v, RealCopy (W L) v) → RealCopy (W L) v := by
    by_cases h : ∃ v, RealCopy (W L) v
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,fun _ => hv⟩
    exact ⟨⟨0,0,.nil 0⟩,fun he => False.elim (h he)⟩
  choose V hV using chooseV
  have hp : ∀ᶠ L in 𝓝[>] 0, RealCopy (W L) (V L) := by
    filter_upwards [small_uniform (J.restore i) 2,hw,small_pos] with L h₁ h₂ hL
    exact hV L (h₁ (2*L) (by positivity) le_rfl _ (by linarith only [h₂.2]))
  obtain ⟨D,hD,hD'⟩ := hk.copy hβ i
  let M := |E+Bstar ν k|+1
  have hM : 0 < M := by unfold M; positivity
  have h₀ := (he.add ha).eventually_le_const
    ((le_abs_self _).trans_lt (lt_add_one _) : E+Bstar ν k < M)
  have h₁ : ∀ᶠ L in 𝓝[>] 0, |(V L).e| ≤ 2*D^2*M*L^(2*k+2) ∧
      |(V L).z-(β*(W L).energy-d*(W L).amplitude k)| ≤ 2*D*M*L*L^(2*k+1) := by
    filter_upwards [small_pos,hp,hw,small_uniform hD' 2,h₀] with L hL h₁ h₂ h₃ h₄
    obtain ⟨h₅,h₆⟩ := h₃ (2*L) (by positivity) le_rfl h₂.1 (by linarith only [h₂.2]) h₁
    rw [← add_div,div_le_iff₀ (by positivity)] at h₄
    constructor
    · apply h₅.trans
      rw [show 2*k+2=2*k+1+1 by omega,pow_succ L (2*k+1)]
      linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ D^2*L)]
    · exact h₆.trans (by linarith only [mul_le_mul_of_nonneg_left h₄ (mul_pos hD hL).le])
  refine ⟨V,2*D^2*M,by positivity,?_,?_⟩
  · filter_upwards [hp,h₁] with L hv h₂
    exact ⟨hv,h₂.1⟩
  have h₂ : Tendsto (fun L => ((V L).z-(β*(W L).energy-d*(W L).amplitude k))/L^(2*k+1))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hd : Tendsto (fun L => 2*D*M*L) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((continuous_const.mul continuous_id').tendsto 0) :
        Tendsto (fun L => 2*D*M*L) (𝓝[>] 0) (𝓝 (2*D*M*0)))
    refine squeeze_zero' (Eventually.of_forall fun L => abs_nonneg _) ?_ hd
    filter_upwards [small_pos,h₁] with L hL hh
    rw [Function.comp_apply,abs_div,abs_of_pos (pow_pos hL _),div_le_iff₀ (by positivity)]
    exact hh.2
  have h₃ := h₂.add (he.sub (ha.const_mul d))
  rw [zero_add] at h₃
  apply h₃.congr'
  filter_upwards with L
  ring

theorem Realizes.lift (J : Shape F k) (h : Realizes F k i N₀ ν β E) (hβ : 0 < β)
    (hk : Key F k β d) : Lifted F k i N₀ ν β d E := by
  obtain ⟨W,hw,ht,ha,he⟩ := h
  have hs : ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ (W L).time ≤ 4*L := by
    filter_upwards [hw,small_pos] with L hL hl
    exact ⟨hL.1,by linarith only [hL.2.2,hl]⟩
  obtain ⟨V,M,hM,hv,hz⟩ := hk.lift_limits J hβ W hs ha he
  refine ⟨W,V,M,hM,?_,?_,ha,he,hz⟩
  · filter_upwards [hv,hw] with L h₀ h₁
    rw [← h₀.1.counts.2.1,← h₀.1.counts.1]
    exact ⟨h₀.1,h₁.1,h₁.2.1,h₁.2.2,h₀.2⟩
  exact ht.congr' (hv.mono fun L hL => by rw [hL.1.counts.1])

theorem Jet.attain_lift (A : Jet J) (h : Relative F k A.β A.d)
    (i : Kind) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N₀ L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    {f : ℝ → ℝ} (hf : Density f) :
    Lifted F k i N₀ J.ν A.β A.d (A.K i/μ^i.power * expense J.ν i f) :=
  (A.attain i hμ hN hf).lift J A.βpos (h.key J A.βpos A.dpos)

end Switching.Two
