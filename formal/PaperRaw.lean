module
public import MCSSStatementBase

public import PaperRiemann

@[expose] public section

/-! Removing the auxiliary normalisations in the Riemann sums.
For a cell of length h and midpoint value x, the energy model uses
x²h^j and the other moment uses x^(2k) h. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f X ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {a b s L K m r ν t C c ε δ : ℝ}
  {n j q k : ℕ} {i : Kind} {Φ : Plane → ℝ}

variable {A B : ℕ} {U : ℕ → ℝ} {N : ℝ → ℕ} {μ ν₁ β d : ℝ} {s₀ : ℝ → ℝ}
  {D : ℝ → Partition} {H : ℝ → ℝ → ℝ}

def powers (A B : ℕ) (p : Plane) := p.1^(2*A)*p.2^B
def rawSum (A B : ℕ) (w U : ℕ → ℝ) (L : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (U j)^(2*A)*(L*stepSize w j)^B

theorem normalize_cell (hL : 0 < L) (U w : ℕ → ℝ) (j A B q : ℕ) :
    stepSize w j*powers A B (ordinate q w U L j) =
      (q:ℝ)^B/L^(2*A+(B+1))*((U j)^(2*A)*(L*stepSize w j)^(B+1)) := by
  simp only [powers,ordinate,div_pow,mul_pow,pow_add,pow_succ]
  rw [pow_mul (|U j|),sq_abs,← pow_mul]
  field_simp

theorem normalize_sum (hL : 0 < L) (w U : ℕ → ℝ) (n A B q : ℕ) :
    quadrature w (powers A B ∘ ordinate q w U L) n =
      (q:ℝ)^B/L^(2*A+(B+1))*rawSum A (B+1) w U L n := by
  rw [quadrature,rawSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => normalize_cell hL _ _ _ _ _ _

def Partition.raw (D : Partition) (X : ℝ → ℝ) (L : ℝ) (A B : ℕ) :=
  rawSum A B D.l (D.leftMid X L) L D.n + rawSum A B D.r (D.rightMid X L) L D.p

theorem Partition.normalize (D : Partition) (X : ℝ → ℝ) (hL : 0 < L) (A B q : ℕ) :
    D.sum X L q (powers A B) =
      (q:ℝ)^B/L^(2*A+(B+1))*D.raw X L A (B+1) := by
  rw [sum,normalize_sum hL,normalize_sum hL,raw,mul_add]

theorem Partition.energy (D : Partition) (X : ℝ → ℝ) (hL : 0 < L) (hq : 0 < (q:ℝ))
    (hk : 4 ≤ k) (i : Kind) :
    D.raw X L 1 i.j / L^(2*k+1) = D.sum X L q (energyTerm i)/((q:ℝ)*L^(gamma k i))^i.power := by
  rw [show energyTerm i = powers 1 i.power from rfl,D.normalize X hL,gamma_power _ _ hL,
    ← i.scale_eq hk,pow_add _ (i.j+2),show 2*1+(i.power+1) = i.j+2 by unfold Kind.j; omega]
  change D.raw X L 1 i.j / _ = _*(D.raw X L 1 i.j) / _
  field_simp

theorem Partition.moment (D : Partition) (X : ℝ → ℝ) (hL : 0 < L) (k q : ℕ) :
    D.raw X L k 1 / L^(2*k+1) = D.sum X L q (momentTerm k) := by
  have he : momentTerm k = powers k 0 := by ext; simp [momentTerm,powers]
  rw [he,D.normalize X hL,pow_zero,one_div,div_eq_inv_mul]

theorem Mesh.summation (B : Mesh X ψ f N s₀ D C)
    (R : Reference X g ψ c ν r K) (hf : Density f) (hk : 4 ≤ k)
    (hμ : 0 < μ) (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    Tendsto (fun L => (D L).raw X L 1 i.j/L^(2*k+1)) (𝓝[>] 0)
      (𝓝 (expense ν i f/μ^i.power)) ∧
    Tendsto (fun L => (D L).raw X L k 1/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)) := by
  constructor
  · apply ((B.energy R hf i).div (hN.pow i.power) (pow_ne_zero _ hμ.ne')).congr'
    filter_upwards [small_pos,B.counts.eventually (eventually_gt_atTop 0)] with L hL hq
    exact ((D L).energy X hL hq hk i).symm
  apply (B.high R hf k).congr'
  filter_upwards [small_pos] with L hL
  exact ((D L).moment X hL k (N L)).symm

theorem Data.summation {P : ℝ≥0} (A : Data g H ψ k c ν ν₁ β d) (hf : Density f)
    (hp : LipschitzOnWith P f (Icc 0 1)) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ X r K, Reference X g ψ c ν r K ∧ ∃ s₀ D C, Mesh X ψ f N s₀ D C ∧
      Tendsto (fun L => (D L).raw X L 1 i.j/L^(2*k+1)) (𝓝[>] 0)
        (𝓝 (expense ν i f/μ^i.power)) ∧
      Tendsto (fun L => (D L).raw X L k 1/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)) := by
  obtain ⟨X,r,K,R,s₀,D,C,B,_⟩ := A.riemann hf hp hμ hN
  exact ⟨X,r,K,R,s₀,D,C,B,B.summation R hf A.order hμ hN⟩

end Switching.Two.Paper
