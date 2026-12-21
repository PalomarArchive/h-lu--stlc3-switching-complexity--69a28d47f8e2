module
public import MCSSStatementBase

public import TraceEnvelope
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-! Extract one uniformly convergent subsequence of Lipschitz
envelopes on the unit interval. The scalar extension is constant
outside the interval. -/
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

open BoundedContinuousFunction
abbrev Domain := Icc (0:ℝ) 1

theorem compact_curves (hν : 0 < ν) (f : ℕ → ℝ → ℝ)
    (hlip : ∀ n, LipschitzWith ⟨ν,hν.le⟩ (f n)) (hb : ∀ n, ∀ t ∈ Domain, f n t ∈ Domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Domain, |f (σ n) t-g t| ≤ ε := by
  let A : ℕ → BoundedContinuousFunction Domain ℝ := fun n =>
    mkOfCompact ⟨fun x => f n x, (hlip n).continuous.comp continuous_subtype_val⟩
  have h₁ (v : BoundedContinuousFunction Domain ℝ) (x : Domain) (h : v ∈ range A) :
      v x ∈ Domain := by
    obtain ⟨n,rfl⟩ := h
    exact hb n x x.property
  have h₂ : Equicontinuous (fun v : range A => (v.val : Domain → ℝ)) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε he
    refine ⟨ε/ν,by positivity,?_⟩
    intro y hy v
    obtain ⟨v,⟨n,rfl⟩⟩ := v
    have h₃ := (lt_div_iff₀ hν).mp hy
    have h₄ := (hlip n).dist_le_mul (x:ℝ) (y:ℝ)
    change dist (f n x) (f n y) ≤ ν*dist x y at h₄
    change dist (f n x) (f n y) < ε
    rw [dist_comm] at h₃
    linarith only [h₃,h₄]
  have h₃ := arzela_ascoli Domain isCompact_Icc (range A) h₁ h₂
  obtain ⟨v,_,σ,hσ,hv⟩ := h₃.tendsto_subseq
    (x := A) (fun n => subset_closure (mem_range_self n))
  let g := fun t => v (projIcc 0 1 zero_le_one t)
  refine ⟨σ,hσ,g,v.continuous.comp continuous_projIcc,?_⟩
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hv ε he] with n hn t ht
  unfold g
  rw [projIcc_of_mem _ ht]
  have h₄ := (dist_coe_le_dist (f := A (σ n)) (g := v) ⟨t,ht⟩).trans hn.le
  rw [Real.dist_eq] at h₄
  exact h₄

end Switching.Two
