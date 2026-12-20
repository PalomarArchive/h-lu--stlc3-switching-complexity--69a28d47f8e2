import ClockLimit

/-! Original-coordinate density limits with the constants computed
from the three pairs. The statements quantify over both input sets. -/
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


def unitPrice (i : Kind) (endK pcK : ℝ) := match i with
  | .ends => endK
  | .interval => pcK

def DensityLaw (G F : Pair) (k : ℕ) (ν β d endK pcK : ℝ) : Prop :=
  ∀ (i : Kind) (μ : ℝ) (N₀ : ℝ → ℕ), 0 < μ →
    Tendsto (fun L : ℝ => (N₀ L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ) →
    ∀ f : ℝ → ℝ, Density f → OriginalLimits G F k i N₀ ν β d
      (unitPrice i endK pcK/μ^i.power * expense ν i f)

theorem Jet.densityLaw (A : Jet J) {S : Shear}
    (h : Relative F k A.β A.d) (hc : Clocks G F S) :
    DensityLaw G F k J.ν A.β A.d (A.K .ends) (A.K .interval) := by
  intro i μ N₀ hμ hN f hf
  have he : unitPrice i (A.K .ends) (A.K .interval) = A.K i := by cases i <;> rfl
  rw [he]
  exact A.attain_original h hc i hμ hN hf

theorem Affine.densities :
    DensityLaw Affine.fields Affine.model 4 (2/3) (3/2) (369589791/1120) (1/8) (289/1080) := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := Affine.coefficients
  have h := A.densityLaw (by rw [hβ,hd]; exact Affine.relative) Affine.clocks
  norm_num [Jet.K,hν,hβ,hd,h₁,h₂] at h ⊢
  exact h

theorem Quadratic.densities :
    DensityLaw Quadratic.fields Quadratic.model 4 (1/2) 1 (7/16) (1/12) (1/46080) := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := Quadratic.coefficients
  have h := A.densityLaw (by rw [hβ,hd]; exact Quadratic.relative) Quadratic.clocks
  norm_num [Jet.K,hν,hβ,hd,h₁,h₂] at h ⊢
  exact h

theorem Family.densities (k : ℕ) (hk : 4 ≤ k) :
    DensityLaw (Family.fields k) (Family.model k) k (1/2) 1 1 (1/12) (1/2880) := by
  obtain ⟨J,A,_,hν,_,hβ,hd,h₁,h₂⟩ := Family.coefficients k hk
  have h := A.densityLaw (by rw [hβ,hd]; exact Family.relative k) (Family.clocks k)
  norm_num [Jet.K,hν,hβ,hd,h₁,h₂] at h ⊢
  exact h

end Switching.Two
