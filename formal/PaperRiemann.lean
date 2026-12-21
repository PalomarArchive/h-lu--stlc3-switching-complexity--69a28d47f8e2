module
public import MCSSStatementBase

public import PaperPartition

@[expose] public section

/-! The Riemann sum in §5, for any rounded grids with the prescribed
relative mesh error. Both cost and high moment follow from one limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f X ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {a b s L K m r ν t C c ε δ : ℝ}
  {n j q k : ℕ} {i : Kind} {Φ : Plane → ℝ}

variable {N : ℝ → ℕ} {μ ν₁ β d : ℝ} {s₀ : ℝ → ℝ} {D : ℝ → Partition}
  {H : ℝ → ℝ → ℝ}

structure Mesh (X ψ f : ℝ → ℝ) (N : ℝ → ℕ) (s₀ : ℝ → ℝ) (D : ℝ → Partition) (C : ℝ) :
    Prop where
  constant : 0 < C
  counts : Tendsto (fun L : ℝ => (N L:ℝ)) (𝓝[>] 0) atTop
  midpoint : Tendsto (fun L => s₀ L/L) (𝓝[>] 0) (𝓝 (1/2))
  grids : ∀ᶠ L in 𝓝[>] 0, Join X ψ L (s₀ L) ∧ (D L).Valid f (s₀ L/L) (N L) C

theorem Mesh.riemann (B : Mesh X ψ f N s₀ D C)
    (R : Reference X g ψ c ν r K) (hf : Density f) (hΦ : Continuous Φ) :
    Tendsto (fun L => (D L).sum X L (N L) Φ) (𝓝[>] 0)
      (𝓝 (∫ t in (0:ℝ)..1, Φ (target ν f t))) := by
  obtain ⟨m,hm,hv⟩ := density_floor hf
  have h₁ : Tendsto (fun L : ℝ => C/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop B.counts
  have h₂ : Tendsto (fun L : ℝ => (2/m)/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop B.counts
  let U := K+2*ν*(K/(c*ν^2))
  have h₃ : Tendsto (fun L : ℝ => U*L+(2/m)/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hx.const_mul U).add h₂
  have h₄ : Tendsto (fun L : ℝ => C/(N L:ℝ)/m) (𝓝[>] 0) (𝓝 0) := by
    simpa using h₁.div_const m
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := uniform_test (target_cont hf ν) hΦ (half_pos he)
  filter_upwards [small_pos,small_lt R.radius,B.grids,B.counts.eventually (eventually_gt_atTop 0),
    h₁.eventually (gt_mem_nhds one_pos),h₃.eventually (gt_mem_nhds hδ),h₄.eventually (gt_mem_nhds hδ)]
    with L hL hl hg hq hu h₅ h₆
  rw [Real.dist_eq]
  exact (hg.2.sum_bound R hL hl.le hg.1 hf hm hv hq B.constant hu.le hΦ hd
    (max_le h₅.le h₆.le)).trans_lt (half_lt_self he)

def energyTerm (i : Kind) (p : Plane) := p.1^2*p.2^i.power
def momentTerm (k : ℕ) (p : Plane) := p.1^(2*k)

theorem Mesh.energy (B : Mesh X ψ f N s₀ D C)
    (R : Reference X g ψ c ν r K) (hf : Density f) (i : Kind) :
    Tendsto (fun L => (D L).sum X L (N L) (energyTerm i)) (𝓝[>] 0) (𝓝 (expense ν i f)) := by
  have h := B.riemann R hf (show Continuous (energyTerm i) by unfold energyTerm; fun_prop)
  simpa only [energyTerm,target,expense,div_pow,one_pow,mul_one_div] using h

theorem Mesh.high (B : Mesh X ψ f N s₀ D C)
    (R : Reference X g ψ c ν r K) (hf : Density f) (k : ℕ) :
    Tendsto (fun L => (D L).sum X L (N L) (momentTerm k)) (𝓝[>] 0) (𝓝 (Bstar ν k)) := by
  have h := B.riemann R hf (show Continuous (momentTerm k) by unfold momentTerm; fun_prop)
  rw [← Kind.tent_high k R.active.1]
  exact h

theorem Data.riemann {P : ℝ≥0} (A : Data g H ψ k c ν ν₁ β d) (hf : Density f)
    (hp : LipschitzOnWith P f (Icc 0 1)) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ X r K, Reference X g ψ c ν r K ∧ ∃ s₀ D C, Mesh X ψ f N s₀ D C ∧
      Tendsto (fun L => (D L).sum X L (N L) (energyTerm i)) (𝓝[>] 0) (𝓝 (expense ν i f)) ∧
      Tendsto (fun L => (D L).sum X L (N L) (momentTerm k)) (𝓝[>] 0) (𝓝 (Bstar ν k)) := by
  obtain ⟨X,r,K,R,s₀,C,hC,ht,_,hh⟩ := A.mesh hf hp hμ hN
  have h (L : ℝ) : ∃ D : Partition, Rounded f (s₀ L/L) (N L) C →
      D.Valid f (s₀ L/L) (N L) C := by
    by_cases ha : Rounded f (s₀ L/L) (N L) C
    · obtain ⟨D,hD⟩ := Partition.of_rounded ha
      exact ⟨D,fun _ => hD⟩
    exact ⟨⟨0,0,0,0⟩,fun h => False.elim (ha h)⟩
  choose D hd using h
  have hb : Mesh X ψ f N s₀ D C :=
    ⟨hC,counts_top A.order hμ hN,ht,hh.mono fun _ h => ⟨h.1,hd _ h.2⟩⟩
  exact ⟨X,r,K,R,s₀,D,C,hb,hb.energy R hf i,hb.high R hf k⟩

end Switching.Two.Paper
