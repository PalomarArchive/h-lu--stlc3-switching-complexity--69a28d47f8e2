module

public import AuxSeed.TwoFill
public import AuxSeed.SwitchGeometry

@[expose] public section

/-! Transfer to the original clock and the Euclidean metric. The budget
is selected before the target point. Every witness uses a nonempty word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind}

def Sufficient (F : Pair) (k : ℕ) (i : Kind) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ T in 𝓝[>] 0, ∃ N : ℕ,
    (N:ℝ)^i.power*T^(timePower k i) ≤ D ∧
    euclidean (c*T^(2*k+1)) ⊆ reach F i.allows T N

theorem Chart.control (H : Chart F G) :
    ∃ B s : ℝ, 0 < B ∧ 0 < s ∧ ∀ q : State, ‖q‖ ≤ s → ‖H.out q‖ ≤ B*‖q‖ := by
  obtain ⟨K,A,hA,h⟩ := H.smooth.exists_lipschitzOnWith
  obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hA
  refine ⟨(K:ℝ)+1,s,by positivity,hs,?_⟩
  intro q hq
  have h1 := h.norm_sub_le (hb (mem_closedBall_zero_iff.mpr hq)) (mem_of_mem_nhds hA)
  rw [H.out_zero,sub_zero,sub_zero] at h1
  linarith only [h1,norm_nonneg q]

theorem Chart.sufficient (H : Chart F G) (J : Shape G k) (i : Kind) :
    Sufficient F k i := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨c,D,hc,hD,hcover⟩ := U.cover i
  obtain ⟨B,s,hB,hs,hctrl⟩ := H.control
  obtain ⟨δ,hδ,hreal⟩ := H.to_real
  let c' := c/B/50^(2*k+1)
  have hc' : 0 < c' := by unfold c'; positivity
  refine ⟨c',8^i.power*50^(timePower k i)*D,hc',by positivity,?_⟩
  have ht : Tendsto (fun T : ℝ => T/50) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh : Continuous (fun T : ℝ => T/50) := by fun_prop
    refine ⟨?_,small_pos.mono fun _ hr => div_pos hr (by norm_num : (0:ℝ)<50)⟩
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using hh.tendsto (0:ℝ)
  filter_upwards [small_pos,ht.eventually hcover,small_lt hδ,
    small_power c' hs (show 0 < 2*k+1 by omega)] with T hT h1 h2 h3
  obtain ⟨n,hn,hn',hw⟩ := h1
  refine ⟨4*n+3,?_,?_⟩
  · have h4 : ((4*n+3:ℕ):ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast (by omega : 4*n+3 ≤ 8*n)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 i.power)
      (pow_nonneg hT.le (timePower k i))).trans
    rw [mul_pow,show (8:ℝ)^i.power*n^i.power*T^(timePower k i) =
      8^i.power*50^(timePower k i)*((n:ℝ)^i.power*(T/50)^(timePower k i)) by
        rw [div_pow]; field_simp]
    exact mul_le_mul_of_nonneg_left hn' (by positivity)
  · intro q hq
    have h4 := euclidean_box (show 0 < c'*T^(2*k+1) by positivity) hq
    have h5 : ‖H.out q‖ ≤ c*(T/50)^(2*k+1) := by
      apply (hctrl q (h4.trans h3)).trans
      apply (mul_le_mul_of_nonneg_left h4 hB.le).trans_eq
      unfold c'
      rw [div_pow]
      field_simp
    obtain ⟨w,hw0,hwn,hwt⟩ := hw _ h5
    obtain ⟨v,hv,hvt⟩ := hreal i.pc w (by linarith)
    exact ⟨v,by omega,by omega,by linarith⟩

def allReach (F : Pair) (C : Alphabet) (T : ℝ) := ⋃ N : ℕ, reach F C T N

theorem reach_time {S T : ℝ} (h : S ≤ T) (N : ℕ) :
    reach F C S N ⊆ reach F C T N := by
  rintro a ⟨w,hp,hn,hw⟩
  exact ⟨w,hp,hn,hw.trans_le h⟩

theorem reach_count {T : ℝ} {m n : ℕ} (h : m ≤ n) :
    reach F C T m ⊆ reach F C T n := by
  rintro a ⟨w,hp,hn,hw⟩
  exact ⟨w,hp,by omega,hw⟩

theorem Sufficient.every (H : Sufficient F k i) {T : ℝ} (hT : 0 < T) :
    ∃ N : ℕ, (0:State) ∈ interior (reach F i.allows T N) := by
  obtain ⟨c,D,hc,_,hw⟩ := H
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hw
  have hp := lt_min hT (show 0 < s from hs)
  obtain ⟨N,_,hb⟩ := hs' (show min T s ∈ Ioc (0:ℝ) s from ⟨hp,min_le_right _ _⟩)
  exact ⟨N,ball_interior (by positivity : 0 < c*(min T s)^(2*k+1))
    (hb.trans (reach_time (min_le_left _ _) N))⟩

theorem Sufficient.stlc (H : Sufficient F k i) : STLC F i.allows := by
  intro T hT
  obtain ⟨N,hN⟩ := H.every hT
  exact interior_mono (subset_iUnion _ N) hN

end ProofSeedSwitching.Two
