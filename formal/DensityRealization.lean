module
public import MCSSStatementBase

public import DensityHolder

@[expose] public section

/-! Realisation of both limiting integral values. Extra cost can be
paid by reducing the active mesh budget from μ to a smaller μ₀. This
argument only prescribes the two integrals, not the local distribution
of the mesh. It needs no slack in the as-given segment budget. -/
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


theorem Kind.adjust (i : Kind) (hμ : 0 < μ) (hx : 0 < x) (h : x ≤ y) :
    ∃ μ₀, 0 < μ₀ ∧ μ₀ ≤ μ ∧ μ₀^i.power = μ^i.power*x/y := by
  have hy := hx.trans_le h
  have h₁ : 0 < μ^i.power*x/y := by positivity
  have h₂ := (kind_pos i).ne'
  refine ⟨_,Real.rpow_pos_of_pos h₁ ((i.power:ℝ)⁻¹),?_,Real.rpow_inv_natCast_pow h₁.le h₂⟩
  apply le_of_pow_le_pow_left₀ h₂ hμ.le
  rw [Real.rpow_inv_natCast_pow h₁.le h₂,div_le_iff₀ hy]
  exact mul_le_mul_of_nonneg_left h (pow_pos hμ _).le

theorem Jet.realizes_cost (A : Jet J) (i : Kind) (hμ : 0 < μ)
    (hN : BudgetFloor N₀ k i μ) (h : (Astar J.ν i)^i.j ≤ E) :
    Realizes F k i N₀ J.ν A.β (A.K i/μ^i.power * E) := by
  have hx := pow_pos (Astar_pos J.νpos i) i.j
  have hy := hx.trans_le h
  obtain ⟨μ₀,h₀,h₁,h₂⟩ := i.adjust hμ hx h
  have hp : A.price i μ₀ = A.K i/μ^i.power * E := by
    rw [price,h₂]
    have := Astar_pos J.νpos i
    field_simp
  rw [← hp]
  exact A.realizes i h₀ (fun r hr => hN r (hr.trans_le h₁))

theorem Jet.attain (A : Jet J) (i : Kind) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N₀ L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ))
    {f : ℝ → ℝ} (hf : Density f) :
    Realizes F k i N₀ J.ν A.β (A.K i/μ^i.power * expense J.ν i f) :=
  A.realizes_cost i hμ (budgetFloor_of_limit hN le_rfl) (hf.lower i J.νpos)

end Switching.Two
