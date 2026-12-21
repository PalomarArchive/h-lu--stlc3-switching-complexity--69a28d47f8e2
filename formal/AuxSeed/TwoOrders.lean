module

public import AuxSeed.TwoUpper

@[expose] public section

/-! The minimum is over switch budgets. We use the real exponent γ,
including half-integral exponents, and the original Euclidean inradius. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {T : ℝ} {N : ℕ}

def minimum (F : Pair) (C : Alphabet) (T : ℝ) :=
  sInf {N : ℕ | (0:State) ∈ interior (reach F C T N)}

def radius (F : Pair) (C : Alphabet) (T : ℝ) (N : ℕ) :=
  inradius (reach F C T N)
def fullRadius (F : Pair) (C : Alphabet) (T : ℝ) :=
  inradius (allReach F C T)

theorem minimum_le (h : (0:State) ∈ interior (reach F C T N)) : minimum F C T ≤ N :=
  Nat.sInf_le (s := {n : ℕ | (0:State) ∈ interior (reach F C T n)}) h

theorem Sufficient.minimum_mem (H : Sufficient F k i) (hT : 0 < T) :
    (0:State) ∈ interior (reach F i.allows T (minimum F i.allows T)) :=
  Nat.sInf_mem (s := {n : ℕ | (0:State) ∈ interior (reach F i.allows T n)}) (H.every hT)

def gamma (k : ℕ) (i : Kind) : ℝ := (timePower k i:ℝ) / i.power

theorem kind_pos (i : Kind) : 0 < i.power := by cases i <;> decide

theorem gamma_ends (hk : 4 ≤ k) : gamma k .ends = (k:ℝ)-2 := by
  unfold gamma timePower
  rw [Kind.power,Nat.cast_sub (by omega)]
  push_cast
  ring

theorem gamma_pc (hk : 4 ≤ k) : gamma k .interval = ((k:ℝ)-3)/2 := by
  unfold gamma timePower
  rw [Kind.power,Nat.cast_sub (by omega)]
  push_cast
  ring

theorem gamma_power (k : ℕ) (i : Kind) (hT : 0 < T) (N : ℕ) :
    ((N:ℝ)*T^(gamma k i))^i.power = (N:ℝ)^i.power*T^(timePower k i) := by
  have hp : 0 < (i.power:ℝ) := by exact_mod_cast kind_pos i
  rw [mul_pow,← Real.rpow_mul_natCast hT.le,gamma,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]

theorem Necessary.under (hk : 4 ≤ k) (H : Necessary F k i) :
    ∃ l D : ℝ, 0 < l ∧ 0 < D ∧ ∀ᶠ T in 𝓝[>] 0,
      D*T^(2*k+1) ∈ upperBounds (radii (allReach F i.allows T)) ∧
      ∀ (N : ℕ) (z : ℝ), z < 0 → (0,0,z) ∈ reach F i.allows T N →
        l ≤ (N:ℝ)*T^(gamma k i) := by
  obtain ⟨δ₀,hδ₀,hmiss⟩ := H.blocked hk 0
  obtain ⟨D,δ,hD,hδ,hreq⟩ := H
  let A := D*2^i.power
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A⁻¹^((i.power:ℝ)⁻¹),D,by positivity,hD,?_⟩
  filter_upwards [small_pos,small_lt hδ,small_lt hδ₀] with T hT ht ht'
  constructor
  · apply radius_upper (by positivity)
    intro z hz hw
    obtain ⟨N,hN⟩ := mem_iUnion.mp hw
    exact (hreq T hT ht.le N z hz hN).2
  intro N z hz hw
  have hn : 1 ≤ N := by
    by_contra! h
    have : N = 0 := by omega
    subst N
    exact hmiss z hz (reach_time ht'.le _ hw)
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := (kind_pos i).ne'
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hp).mp
  rw [Real.rpow_inv_natCast_pow (by positivity) hp,gamma_power k i hT]
  apply (inv_le_iff_one_le_mul₀ ha).mpr
  have h1 := (hreq T hT ht.le N z hz hw).1
  have h2 := pow_le_pow_left₀ (by positivity) (show (N:ℝ)+1 ≤ 2*N by linarith) i.power
  refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hD.le)
    (pow_nonneg hT.le _)).trans_eq ?_)
  unfold A
  rw [mul_pow]
  ring

def OrderLaw (F : Pair) (C : Alphabet) (g : ℝ) (p : ℕ) : Prop :=
  ∃ l L c D : ℝ, 0 < l ∧ 0 < L ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ T in 𝓝[>] 0,
    (minimum F C T:ℝ)*T^g ∈ Icc l L ∧
    fullRadius F C T ∈ Icc (c*T^p) (D*T^p) ∧
    (∃ N : ℕ, (N:ℝ)*T^g ≤ L ∧ euclidean (c*T^p) ⊆ reach F C T N) ∧
    ∀ N : ℕ, (N:ℝ)*T^g < l → ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F C T N

theorem orders (hk : 4 ≤ k) (lo : Necessary F k i) (hi : Sufficient F k i) :
    OrderLaw F i.allows (gamma k i) (2*k+1) := by
  have hm {T : ℝ} (hT : 0 < T) := hi.minimum_mem hT
  obtain ⟨l,D,hl,hD,hreq⟩ := lo.under hk
  obtain ⟨c,B,hc,hB,hcov⟩ := hi
  let L := B^((i.power:ℝ)⁻¹)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨l,L,c,D,hl,hL,hc,hD,?_⟩
  filter_upwards [small_pos,hreq,hcov] with T hT h1 h2
  obtain ⟨N,hN,hball⟩ := h2
  have hp := (kind_pos i).ne'
  have h3 : (N:ℝ)*T^(gamma k i) ≤ L := by
    apply (pow_le_pow_iff_left₀ (by positivity) hL.le hp).mp
    rw [gamma_power k i hT]
    unfold L
    rwa [Real.rpow_inv_natCast_pow hB.le hp]
  have hr : 0 < c*T^(2*k+1) := by positivity
  have h4 : euclidean (c*T^(2*k+1)) ⊆ allReach F i.allows T :=
    hball.trans (subset_iUnion _ N)
  obtain ⟨z,hz,hw⟩ := interior_axis (hm hT)
  refine ⟨⟨h1.2 _ _ hz hw,?_⟩,
    ⟨inradius_ge ⟨_,h1.1⟩ hr h4,inradius_upper h1.1⟩,⟨N,h3,hball⟩,
    fun _ h _ hz hw => h.not_ge (h1.2 _ _ hz hw)⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (minimum_le (ball_interior hr hball)))
    (Real.rpow_nonneg hT.le _)).trans h3

end ProofSeedSwitching.Two
