module

public import AuxSeed.DensityProject
public import AuxSeed.SharpJensen

@[expose] public section

/-! Normalization of the two tent moments on the reference unit interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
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


def tent (ν t : ℝ) := ν*min t (1-t)
theorem cont_tent (ν : ℝ) : Continuous (tent ν) := by unfold tent; fun_prop
theorem tent_nonneg (hν : 0 ≤ ν) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ tent ν t :=
  mul_nonneg hν (le_min ht.1 (sub_nonneg.mpr ht.2))

open MeasureTheory

theorem integral_tent (hν : 0 < ν) (f I : ℝ → ℝ) (hf : Continuous f)
    (hI : Continuous I) (hI₀ : I 0 = 0)
    (hD : ∀ x : ℝ, 0 < x → HasDerivAt I (f x) x) :
    (∫ t in (0:ℝ)..1, f (tent ν t)) = 2/ν * I (ν/2) := by
  have hc : Continuous (fun t => f (tent ν t)) := hf.comp (cont_tent _)
  have hl : (∫ t in (0:ℝ)..(1/2), f (tent ν t)) = ∫ t in (0:ℝ)..(1/2), f (ν*t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    intro t ht
    change f (tent ν t) = f (ν*t)
    rw [tent,min_eq_left (by linarith only [ht.2] : t ≤ 1-t)]
  have hr : (∫ t in (1/2:ℝ)..1, f (tent ν t)) = ∫ t in (0:ℝ)..(1/2), f (ν*t) := by
    convert intervalIntegral.integral_comp_sub_left (a := (1/2:ℝ)) (b := 1)
      (fun x => f (ν*x)) 1 using 1
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      intro t ht
      change f (tent ν t) = f (ν*(1-t))
      rw [tent,min_eq_right (by linarith only [ht.1] : 1-t ≤ t)]
    · norm_num
  have ht : (∫ t in (0:ℝ)..(ν/2), f t) = I (ν/2) - I 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (half_pos hν).le hI.continuousOn
      (fun t ht => hD t ht.1) (hf.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable (1/2) 1),hl,hr,intervalIntegral.integral_comp_mul_left f hν.ne',
    mul_zero,show ν*(1/2) = ν/2 by ring,ht,hI₀,smul_eq_mul]
  ring

theorem Kind.tent_low (i : Kind) (hν : 0 < ν) :
    (∫ t in (0:ℝ)..1, (tent ν t)^i.α) = Astar ν i := by
  rw [integral_tent hν (fun x => x^i.α) i.anti (Real.continuous_rpow_const i.αpos.le)
    i.cont_anti i.anti_zero (fun _ hx => i.danti hx),i.anti_mem (half_pos hν).le,Astar]
  field_simp

theorem Kind.tent_high (k : ℕ) (hν : 0 < ν) :
    (∫ t in (0:ℝ)..1, (tent ν t)^(2*k)) = Bstar ν k := by
  rw [integral_tent hν (fun x => x^(2*k)) (antiHigh k) (continuous_id'.pow _)
    (by unfold antiHigh; fun_prop) (by simp [antiHigh]) (fun x _ => dantiHigh k x),
    antiHigh_eq,Bstar]
  field_simp

end ProofSeedSwitching.Two
