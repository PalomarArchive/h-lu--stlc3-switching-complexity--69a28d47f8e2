module
public import MCSSStatementBase

public import SharpMoments

@[expose] public section

/-! Transfer the sharp upper bound back to physical time. All budgets
use the same sufficiently small time interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

variable {ρ : ℝ} {N : ℕ}

theorem small_uniform {P : ℝ → Prop} (h : ∀ᶠ L in 𝓝[>] 0, P L) (H : ℝ) :
    ∀ᶠ T in 𝓝[>] 0, ∀ L : ℝ, 0 < L → L ≤ H*T → P L := by
  obtain ⟨s,hs,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [small_mul H hs] with T hT L hL ht
  exact hb ⟨hL,ht.trans hT.le⟩

theorem Chart.descend (D : Chart G F) (J : Shape F k) (hp : 1 < ρ) :
    ∀ᶠ T in 𝓝[>] 0, ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
    ∀ {N : ℕ} {z : ℝ}, z < 0 → (0,0,z) ∈ reach G C T N →
      ∃ L : ℝ, ∃ w : Trip F C 0 (0,0,z),
        Descent J L w ∧ L ≤ ρ/2*T ∧ w.len ≤ N+1 := by
  obtain ⟨δ,hδ,h⟩ := D.normal_short hp
  filter_upwards [small_lt hδ,small_uniform J.descent (ρ/2)] with T hT hL C hc N z hz hq
  obtain ⟨v,hv,hn,ht⟩ := hq
  obtain ⟨w,hw,hw'⟩ := cast_witness rfl (D.axis z) (F := F) (C := C)
    (n := v.len) (t := ρ*v.time) (h hc v (ht.le.trans hT.le))
  have h₁ : 0 < w.time/2 := div_pos (w.time_pos_iff.mpr (by rwa [hw])) (by norm_num)
  have h₂ : w.time/2 ≤ ρ/2*T := by linarith only [hw',mul_le_mul_of_nonneg_left ht.le (show 0 ≤ ρ by linarith)]
  exact ⟨_,w,hL _ h₁ h₂ w hc hz (by ring),h₂,hw.trans_le hn⟩

theorem clock_margin {B : ℝ} (k : ℕ) (he : 0 < ε) :
    ∃ ρ δ : ℝ, 1 < ρ ∧ 0 < δ ∧ (B+δ)*(ρ/2)^(2*k+1) ≤ B/2^(2*k+1)+ε := by
  let f := fun x : ℝ => (B+x)*((1+x)/2)^(2*k+1)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < B/2^(2*k+1)+ε := by
    simp only [f,add_zero,one_div,inv_pow]
    rw [← div_eq_mul_inv]
    exact lt_add_of_pos_right _ he
  have h : ∀ᶠ x in 𝓝[>] 0, f x < B/2^(2*k+1)+ε :=
    (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hf⟩ := (small_pos.and h).exists
  exact ⟨1+x,x,by linarith,hx,hf.le⟩

theorem Chart.axis_upper (D : Chart G F) (A : Jet J) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      ∀ {z : ℝ}, z < 0 → (0,0,z) ∈ allReach G C T →
        -z ≤ (A.depth+ε)*T^(2*k+1) := by
  obtain ⟨ρ,δ,hρ,hδ,h⟩ := clock_margin (B := A.d*Bstar J.ν k) k he
  filter_upwards [small_pos,D.descend J hρ,small_uniform (A.unrestricted_bound hδ) (ρ/2)]
    with T hT h₁ h₂ C hc z hz hq
  obtain ⟨N,hn⟩ := mem_iUnion.mp hq
  obtain ⟨L,w,hw,hl,_⟩ := h₁ hc hz hn
  have hL := hw.pos
  have hu := (div_le_iff₀ (pow_pos hL (2*k+1))).mp (h₂ L hL hl hw)
  have hd := A.dpos
  have hb := Bstar_pos J.νpos k
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hl (2*k+1)) (by positivity))
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Chart.full_upper (D : Chart G F) (A : Jet J) (he : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
      BddAbove (radii (allReach G C T)) ∧ fullRadius G C T / T^(2*k+1) ≤ A.depth+ε ∧
      ∀ N : ℕ, BddAbove (radii (reach G C T N)) ∧
        radius G C T N / T^(2*k+1) ≤ A.depth+ε := by
  have := A.depth_pos
  filter_upwards [small_pos,D.axis_upper A he] with T hT h C hc
  have hu := radius_upper (by positivity : 0 ≤ (A.depth+ε)*T^(2*k+1))
    (S := allReach G C T) (fun _ hz hq => h hc hz hq)
  have h₀ : BddAbove (radii (allReach G C T)) := ⟨_,hu⟩
  have hp := pow_pos hT (2*k+1)
  refine ⟨h₀,(div_le_iff₀ hp).mpr (inradius_upper hu),?_⟩
  intro N
  have h₁ := radius_upper (by positivity : 0 ≤ (A.depth+ε)*T^(2*k+1))
    (S := reach G C T N) (fun _ hz hq => h hc hz (mem_iUnion.mpr ⟨N,hq⟩))
  exact ⟨⟨_,h₁⟩,(div_le_iff₀ hp).mpr (inradius_upper h₁)⟩

end Switching.Two
