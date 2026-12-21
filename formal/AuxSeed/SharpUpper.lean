module

public import AuxSeed.SharpTables
public import AuxSeed.SharpObstruction

@[expose] public section

/-! Necessity in the original coordinates and the original clock.
The budget is in switches. The endpoint inequality is uniform over
integer budgets, including budgets which depend irregularly on T. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}


def SharpUpper (F : Pair) (k : ℕ) (i : Kind) (r c : ℝ) : Prop :=
  0 < r ∧ 0 < c ∧
  (∀ x : ℝ, 0 ≤ x → x < c → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
    (N:ℝ)*T^(gamma k i) ≤ x → ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F i.allows T N) ∧
  (∀ x y ε : ℝ, 0 ≤ x → x < y → 0 < ε → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
    (N:ℝ)*T^(gamma k i) ≤ x →
      radius F i.allows T N/T^(2*k+1) ≤ radiusProfile r c i.power y+ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[>] 0, BddAbove (radii (allReach F i.allows T)) ∧
    fullRadius F i.allows T/T^(2*k+1) ≤ r+ε ∧ ∀ N : ℕ,
      BddAbove (radii (reach F i.allows T N)) ∧ radius F i.allows T N/T^(2*k+1) ≤ r+ε)

theorem Chart.sharp_upper (D : Chart G F) (A : Jet J) (i : Kind) :
    SharpUpper G k i A.depth (A.threshold i) :=
  ⟨A.depth_pos,A.threshold_pos i,fun _ hx h => D.subcritical A i hx h,
    fun _ _ _ hx hy he => D.budget_upper A i hx hy he,
    fun _ he => (D.full_upper A he).mono (fun _ h => h i.pc)⟩

theorem Affine.sharp_upper :
    SharpUpper Affine.fields 4 .ends (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    SharpUpper Affine.fields 4 .interval (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) := by
  obtain ⟨J,A,hr,hc,hp⟩ := table
  rw [← hr,← hc,← hp]
  exact ⟨presentation.sharp_upper A .ends,presentation.sharp_upper A .interval⟩

theorem Quadratic.sharp_upper :
    SharpUpper Quadratic.fields 4 .ends (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    SharpUpper Quadratic.fields 4 .interval (7/(9*2^29)) (20*Real.sqrt 7/49) := by
  obtain ⟨J,A,hr,hc,hp⟩ := table
  rw [← hr,← hc,← hp]
  exact ⟨presentation.sharp_upper A .ends,presentation.sharp_upper A .interval⟩

theorem Family.sharp_upper (k : ℕ) (hk : 4 ≤ k) :
    SharpUpper (Family.fields k) k .ends (Rstar (1/2) 1 k) (Cstar (1/2) 1 (1/12) k .ends) ∧
    SharpUpper (Family.fields k) k .interval (Rstar (1/2) 1 k)
      (Cstar (1/2) 1 (1/2880) k .interval) := by
  obtain ⟨J,A,hν,hd,he,hp,_⟩ := table k hk
  have h := And.intro ((presentation k).sharp_upper A .ends) ((presentation k).sharp_upper A .interval)
  simpa only [Jet.depth,Jet.threshold,hν,hd,he,hp] using h

end ProofSeedSwitching.Two
