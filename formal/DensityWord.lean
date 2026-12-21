module
public import MCSSStatementBase

public import DensityTune

@[expose] public section

/-! Candidate words for the two integral limits. The cost on the last
line of Feasible uses the compressed positive count in the endpoint
case and the whole length in the interval case. -/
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

structure AxisWord (F : Pair) (i : Kind) where
  z : ℝ
  trip : Trip F i.allows 0 (0,0,z)

def BudgetFloor (N₀ : ℝ → ℕ) (k : ℕ) (i : Kind) (μ : ℝ) : Prop :=
  ∀ r, r < μ → ∀ᶠ L in 𝓝[>] 0, r ≤ (N₀ L:ℝ)*L^(gamma k i)

theorem budgetFloor_of_limit (h : Tendsto (fun L : ℝ => (N₀ L:ℝ)*L^(gamma k i))
    (𝓝[>] 0) (𝓝 μ)) (h₀ : μ₀ ≤ μ) : BudgetFloor N₀ k i μ₀ :=
  fun _ hr => h.eventually_const_le (hr.trans_le h₀)

namespace AxisWord
variable (w : AxisWord F i)
def halfTime := w.trip.time/2
def depth (k : ℕ) (L : ℝ) := -w.z/L^(2*k+1)

structure Feasible (w : AxisWord F i) (k : ℕ) (μ L : ℝ) (N : ℕ) : Prop where
  neg : w.z < 0
  pos : 0 < w.halfTime
  time : w.halfTime ≤ L
  count : (w.trip.len:ℝ) ≤ i.m*N
  active : (w.trip.pieces i:ℝ)*L^(gamma k i) ≤ μ
end AxisWord

theorem Jet.candidate (A : Jet J) (i : Kind) (hμ : 0 < μ)
    (hN : BudgetFloor N₀ k i μ) (hx : 0 < x) (hx' : x < A.gain i μ) :
    ∀ᶠ L in 𝓝[>] 0, ∃ w : AxisWord F i, w.Feasible k μ L (N₀ L) ∧ x < w.depth k L := by
  obtain ⟨D,s,r,δ,hD,hs,hr,hr',hδ,ht,hn,hz⟩ := A.density_tune i hμ hx'
  obtain ⟨B,_,hb⟩ := A.circuit i hD hδ
  obtain ⟨η,hη,hreg⟩ := J.smooth_trip
  have hm := i.mpos
  have hγ := (small_gamma J.order i).eventually (gt_mem_nhds (mul_pos hm (sub_pos.mpr hr')))
  filter_upwards [small_pos,small_uniform hb s,hN _ hr',small_mul 2 hη,hγ]
    with L hL hh hL' hη' hγ'
  obtain ⟨z,w,hw,hw',_,hZ⟩ := hh (s*L) (mul_pos hs hL) le_rfl
  have htime : w.time ≤ 2*L := by linarith only [hw,mul_le_mul_of_nonneg_right ht.le hL.le]
  have hneg : x*L^(2*k+1) < -z := by
    rw [mul_pow] at hZ
    linarith only [hZ,mul_lt_mul_of_pos_right hz (pow_pos hL (2*k+1))]
  have hneg' : z < 0 := by linarith only [hneg,mul_pos hx (pow_pos hL (2*k+1))]
  have hp : 0 < w.time := by
    apply w.time_pos_iff.mpr
    cases w with
    | nil => simp at hneg'
    | cons => exact Nat.succ_pos _
  have hcount : (w.len:ℝ)*L^(gamma k i) ≤ i.m*r := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hs (gamma k i))
    rw [Real.mul_rpow hs.le hL.le] at hw'
    linarith only [hw',hn]
  obtain ⟨v,hv,hl,ha⟩ := Trip.count i w (hreg w i.pc (htime.trans hη'.le))
  have hl' : (v.len:ℝ) ≤ w.len := Nat.cast_le.mpr hl
  have hpow := Real.rpow_pos_of_pos hL (gamma k i)
  change L^(gamma k i) < i.m*(μ-r) at hγ'
  refine ⟨⟨z,v⟩,⟨hneg',half_pos (hv.symm ▸ hp),?_,?_,?_⟩,?_⟩
  · change v.time/2 ≤ L
    linarith only [hv,htime]
  · apply hl'.trans
    apply le_of_mul_le_mul_right _ hpow
    exact hcount.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL' hm.le)
  · change (v.pieces i:ℝ)*L^(gamma k i) ≤ μ
    apply le_of_mul_le_mul_left _ hm
    linarith only [hcount,hγ',mul_le_mul_of_nonneg_right ha hpow.le]
  · exact (lt_div_iff₀ (pow_pos hL _)).mpr hneg

end Switching.Two
