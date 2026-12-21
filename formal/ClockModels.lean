module
public import MCSSStatementBase

public import ClockError

@[expose] public section

/-! Quantified clocks in both directions of the triangular changes. -/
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

variable {φ : State → State} {ω : State → ℝ}

def Clocks (F G : Pair) (S : Shear) := Accurate F G S.out ∧ Accurate G F S.back

theorem Shear.clocks (S : Shear) (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0)
    (hω : ContDiff ℝ 1 ω) (h₀ : ω 0 = 1) : Clocks F (S.normal F ω) S := by
  constructor
  · have hd := (hω.continuous.comp S.out_smooth.continuous).continuousAt (x := 0)
    have hs : ∀ᶠ q in 𝓝 (0:State), ω (S.out q) ∈ Icc (1/2:ℝ) 2 :=
      hd.eventually_mem (Icc_mem_nhds (by norm_num [h₀]) (by norm_num [h₀]))
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    have hw (q : State) (h : ‖q‖ ≤ r) := hb (mem_closedBall_zero_iff.mpr h)
    have h : Transport F (S.normal F ω) S.out (ω ∘ S.out) r := by
      refine ⟨S.out_smooth.continuous,hω.continuous.comp S.out_smooth.continuous,hw,?_⟩
      intro u _ f t ht hf
      have hv : ω (S.out (f t)) ≠ 0 := by linarith [(hw _ ht).1]
      rw [S.normal_act,S.back_out,Function.comp_apply,smul_inv_smul₀ hv]
      exact S.push_deriv hf
    exact h.accurate hr (by simp [h₀]) (hω.comp S.out_smooth).contDiffAt hF
  · have hs : ∀ᶠ q in 𝓝 (0:State), ω q ∈ Icc (1/2:ℝ) 2 :=
      hω.continuous.continuousAt.eventually_mem (Icc_mem_nhds (by norm_num [h₀]) (by norm_num [h₀]))
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    have hw (q : State) (h : ‖q‖ ≤ r) : 1/2 ≤ ω q ∧ ω q ≤ 2 :=
      hb (mem_closedBall_zero_iff.mpr h)
    let v := fun q => (max (1/2:ℝ) (ω q))⁻¹
    have hv (q : State) (h : ‖q‖ ≤ r) : v q = (ω q)⁻¹ := by
      simp only [v,max_eq_right (hw q h).1]
    have h : Transport (S.normal F ω) F S.back v r := by
      refine ⟨S.back_smooth.continuous,?_,?_,?_⟩
      · exact (continuous_const.max hω.continuous).inv₀ (fun q => by positivity)
      · intro q h
        rw [hv q h]
        obtain ⟨h₁,h₂⟩ := hw q h
        constructor <;> rw [inv_eq_one_div]
        · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
        · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      · intro u _ f t ht hf
        rw [S.normal_act] at hf
        rw [hv _ ht]
        exact S.back_deriv hf
    have hc : ContDiffAt ℝ 1 v 0 := by
      apply (hω.contDiffAt.inv (by simp [h₀] : ω 0 ≠ 0)).congr_of_eventuallyEq
      filter_upwards [closedBall_mem_nhds (0:State) hr] with q hq
      exact hv _ (mem_closedBall_zero_iff.mp hq)
    exact h.accurate hr (by norm_num [v,h₀]) hc (S.smooth_normal hF hω h₀)

theorem Affine.clocks : Clocks Affine.fields Affine.model Affine.coord :=
  Affine.coord.clocks (fun i => (Affine.analytic i 0).contDiffAt)
    Affine.clock_smooth Affine.clock_zero

theorem Quadratic.clocks : Clocks Quadratic.fields Quadratic.model Quadratic.coord :=
  Quadratic.coord.clocks (ω := fun _ => 1) (fun i => (Quadratic.analytic i 0).contDiffAt)
    contDiff_const rfl

theorem Family.clocks (k : ℕ) : Clocks (Family.fields k) (Family.model k) Family.coord :=
  Family.coord.clocks (ω := fun _ => 1) (fun i => (Family.analytic k i 0).contDiffAt)
    contDiff_const rfl

end Switching.Two
