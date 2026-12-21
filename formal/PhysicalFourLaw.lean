module
public import MCSSStatementBase

public import PhysicalLaw
public import Switching

@[expose] public section

/-! Every budget in Appendix A, in path and actual-switch notation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}


theorem four_least (hT : 0 < T) :
    IsLeast {N : ℕ | 2 ≤ N ∧ 1/T < Four.D N} (minimum field T) := by
  rw [four_measurements.1]
  exact (Four.exact_minimum hT).1

theorem four_matching (hT : 0 < T) (ht : T ≤ 1) :
    1/T < (minimum field T:ℝ) ∧ (minimum field T:ℝ) ≤ 1/T+2 := by
  obtain ⟨h₁,N,hN,h₂⟩ := matching hT ht
  have h₃ := least four hT
  have hh : (0:State) ∈ interior (reach field T (minimum field T)) := h₃.1
  rw [four_reach] at hh
  rw [← four_reach] at h₂
  exact ⟨h₁ _ hh,(Nat.cast_le.mpr (h₃.2 h₂)).trans hN⟩

theorem four_inradius (hT : 0 < T) (N : ℕ) :
    (0 < radius field T N ↔ 2 ≤ N ∧ 1/T < Four.D N) ∧
    euclidean (radius field T N) ⊆ segments field T N ∧
    radius field T N/T^5 ≤ Four.profile (N*T) ∧
    euclidean (fullRadius field T) ⊆ all field T := by
  rw [four_measurements.2.1,four_segments]
  refine ⟨(inradius_pos (Four.radius_finite hT N)).trans (Four.budget_test hT N),
    supremal_ball (Four.radius_finite hT N),(Four.normalized hT N).2,?_⟩
  apply supremal_ball
  simp only [all,four_segments]
  exact ⟨_,Four.unrestricted_upper hT⟩

theorem four_asymptotics :
    Tendsto (fun T : ℝ => (minimum field T:ℝ)*T) (𝓝[>] 0) (𝓝 1) ∧
    (∀ n : ℝ → ℕ, ∀ x : ℝ, Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) (𝓝 x) →
      Tendsto (fun T => radius field T (n T)/T^5) (𝓝[>] 0) (𝓝 (Four.profile x))) ∧
    (∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) atTop →
      Tendsto (fun T => radius field T (n T)/T^5) (𝓝[>] 0) (𝓝 1)) ∧
    Tendsto (fun T => fullRadius field T/T^5) (𝓝[>] 0) (𝓝 1) := by
  rw [four_measurements.2.1,four_measurements.2.2]
  refine ⟨?_,fun n _ => Four.finite_law n,Four.infinite_law,Four.unrestricted_law⟩
  have hhi : Tendsto (fun T : ℝ => 1+2*T) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      ((show Continuous (fun T : ℝ => 1+2*T) by fun_prop).tendsto 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards [small_pos,small_lt one_pos] with T hT ht
    exact ((div_lt_iff₀ hT).mp (four_matching hT ht.le).1).le
  filter_upwards [small_pos,small_lt one_pos] with T hT ht
  have h := mul_le_mul_of_nonneg_right (four_matching hT ht.le).2 hT.le
  rwa [add_mul,div_mul_cancel₀ _ hT.ne'] at h

end Switching.Physical
