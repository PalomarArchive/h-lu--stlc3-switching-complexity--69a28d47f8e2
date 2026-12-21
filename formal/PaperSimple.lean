module
public import MCSSStatementBase

public import PaperPinnedMesh
public import PaperPhysicalRecovery

@[expose] public section

/-! Equal reference steps on each arc in Section 3. These two
constructions put the auxiliary comparison exactly on ψ at each node. -/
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
variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}

def uniformDensity (_ : ℝ) : ℝ := 1

theorem uniform_density : Density uniformDensity :=
  ⟨continuousOn_const,fun _ _ => one_pos,by simp [uniformDensity]⟩

theorem uniform_lip : LipschitzOnWith 0 uniformDensity (Icc 0 1) :=
  (LipschitzWith.const 1).lipschitzOnWith

theorem Grid.uniform (p : Grid uniformDensity a b n w) (hj : j < n) :
    stepSize w j = (b-a)/n := by
  simpa [stepSize,mass,uniformDensity] using p.equal_mass j hj

theorem uniform_expense (hν : 0 < ν) (i : Kind) :
    expense ν i uniformDensity = ν^2/12 := by
  have h : expense ν i uniformDensity = Bstar ν 1 := by
    simpa [expense,uniformDensity] using Kind.tent_high 1 hν
  rw [h,Bstar]
  norm_num
  ring

def Simple (G : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (N : ℝ → ℕ)
    (k : ℕ) (c ν ν₁ : ℝ) : (i : Kind) → (ℝ → Trip (scalar G) i.allows 0 0) → Prop
  | .ends, W => Sampled G g ψ uniformDensity N k c ν ν₁ .ends W
  | .interval, W => PinnedSample G g ψ uniformDensity N k c ν W

def simplePrice (c ν ν₁ β : ℝ) (i : Kind) :=
  (match i with | .ends => 1 | .interval => 6 : ℝ) * price c ν ν₁ β i * (ν^2/12)

theorem Data.simple_positive (D₀ : Data g H ψ k c ν ν₁ β d) (i : Kind) :
    0 < simplePrice c ν ν₁ β i := by
  have hν := D₀.signs.2.1.1
  have hp := D₀.price_positive i
  cases i <;> unfold simplePrice <;> positivity

theorem Normal.simple (N₀ : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (i : Kind) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0,
      Simple (centered M ψ) g ψ N k c ν ν₁ i W ∧
      Measured (i := i) k β (simplePrice c ν ν₁ β i/μ^i.power) ν N W ∧
      ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ ((W L).len:ℝ) ≤ i.m*N L+1 := by
  have hv := D₀.signs.2.1.1
  cases i
  · obtain ⟨W,hw,he,hl⟩ := N₀.endpoint_attainment D₀ B₀ uniform_density uniform_lip hμ hN
    rw [uniform_expense hv] at he
    refine ⟨W,hw,?_,?_⟩
    · convert he using 1
      simp only [simplePrice,price,unitPrice,Kind.power]
      ring
    filter_upwards [he.time,hl] with L ht hs
    refine ⟨ht.1,?_⟩
    change ((W L).len:ℝ) ≤ 2*N L+1
    exact_mod_cast hs
  obtain ⟨W,hw,he,hl⟩ := N₀.pinned_attainment D₀ B₀ uniform_density uniform_lip hμ hN
  rw [uniform_expense hv] at he
  refine ⟨W,hw,?_,?_⟩
  · convert he using 1
    simp only [simplePrice,price,unitPrice,Kind.power]
    ring
  filter_upwards [he.time,hl] with L ht hs
  exact ⟨ht.1,by simp [hs,Kind.m]⟩

end Switching.Two.Paper
