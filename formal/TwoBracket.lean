module
public import MCSSStatementBase

public import TwoCap

@[expose] public section

/-! Choice of the two height scales. Both turning times can be made
smaller than any prescribed positive multiple of the arm radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {h r x y d : ℝ}
namespace Closing

variable {A B C K R l t δ : ℝ}

theorem root5 {x : ℝ} (hx : 0 < x) : ∃ y : ℝ, 0 < y ∧ y^5 = x :=
  ⟨_,Real.rpow_pos_of_pos hx _,Real.rpow_inv_natCast_pow hx.le (by decide)⟩

theorem select (hk : 4 ≤ k) (ha : 0 < A) (hb : A ≤ B) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ R in 𝓝[>] 0, ∃ l r : ℝ, 0 < l ∧ l ≤ r ∧ r ≤ R ∧ r ≤ δ*R ∧
      l^5 = A*R^(2*k+1) ∧ r^5 = B*R^(2*k+1) ∧ C*R^k ≤ l^2 := by
  have hd' : 0 < min 1 δ := by positivity
  filter_upwards [small_pos,small_pow B (pow_pos hd' 5) (by omega : 5 < 2*k+1),
    small_pow (C^5) (pow_pos ha 2) (by omega : (2*k+1)*2 < k*5)]
    with R hr hr' he
  have hp := pow_pos hr (2*k+1)
  obtain ⟨l,hl,hl'⟩ := root5 (mul_pos ha hp)
  obtain ⟨r,hr0,hr1⟩ := root5 (mul_pos (ha.trans_le hb) hp)
  have hh : r ≤ min 1 δ*R := by
    apply (pow_le_pow_iff_left₀ hr0.le (mul_nonneg hd'.le hr.le) (by decide : 5 ≠ 0)).mp
    rwa [hr1,mul_pow]
  refine ⟨l,r,hl,?_,hh.trans (mul_le_of_le_one_left hr.le (min_le_left _ _)),
    hh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le),hl',hr1,?_⟩
  · apply (pow_le_pow_iff_left₀ hl.le hr0.le (by decide : 5 ≠ 0)).mp
    rw [hl',hr1]
    exact mul_le_mul_of_nonneg_right hb hp.le
  · apply (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) (by decide : 5 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul l,mul_comm (2:ℕ) 5,pow_mul l,hl',mul_pow,← pow_mul]
    exact he

structure Bracket (U : Room J) (a b : State) (l r : ℝ) : Prop where
  le : l ≤ r
  domain : ∀ h ∈ Icc l r, Good U a h ∧ |b.1| ≤ h/4 ∧ |b.2.1| ≤ h^2/16
  neg : a.2.2+cost J.M*l^5+48*J.M*l*|a.2.2| < b.2.2
  pos : b.2.2 < a.2.2+r^5/50000000-48*J.M*r*|a.2.2|

theorem bracket (U : Room J) (ht : 0 < t) (hK : 0 < K) (hd : 0 < δ) :
    ∀ᶠ R in 𝓝[>] 0, ∀ a b, Below k t K R a → ‖b‖ ≤ t/4*R^(2*k+1) →
    ∃ l r : ℝ, r ≤ δ*R ∧ Bracket U a b l r := by
  let A := t/(4*cost J.M)
  let B := A+50000000*(K+t)
  let C := 1000*(1+K+t)
  have hp := cost_pos J
  have ha : 0 < A := by unfold A; positivity
  have hb : A ≤ B := le_add_of_nonneg_right (by positivity)
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (small J)
  have hm := J.Mpos
  have hk := J.order
  filter_upwards [select hk ha hb hc hd,small_pos,small_lt hs,small_lt (by norm_num : (0:ℝ) < 1),
    small_mul (48*J.M*K) (show 0 < t/4 by positivity),small_mul (1+8*U.L) U.pos]
    with R hsel hR hs0 hr0 hcost hfit a b hbelow hball
  obtain ⟨l,r,hl,hlr,hr,hd',hl5,hr5,hC⟩ := hsel
  obtain ⟨h0,he,hz,hneg⟩ := hbelow
  obtain ⟨hx,hy,hz'⟩ := box.mp hball
  have hp' := pow_pos hR (2*k+1)
  have hp0 := pow_pos hR k
  have ht' := (pow_le_pow_of_le_one hR.le hr0.le (show k ≤ 2*k+1 by omega))
  have hK' := mul_le_mul_of_nonneg_left ht' hK.le
  have ht'' := mul_le_mul_of_nonneg_left ht' ht.le
  unfold C at hC
  have hgap (h : ℝ) (hh : h ∈ Icc l r) :
      48*J.M*h*|a.2.2| ≤ t/4*R^(2*k+1) := by
    have h1 := mul_le_mul (hh.2.trans hr) hz (abs_nonneg _) hR.le
    linarith only [mul_le_mul_of_nonneg_left h1 hm.le,
      mul_le_mul_of_nonneg_right hcost.le hp'.le]
  refine ⟨l,r,hd',hlr,?_,?_,?_⟩
  · intro h hh
    have h1 := hl.trans_le hh.1
    have h2 := hh.2.trans hr
    have hs1 : Small J h := hs' ⟨h1,h2.trans hs0.le⟩
    have h3 : h^2 ≤ h := by simpa [pow_two] using mul_le_of_le_one_right h1.le (h2.trans hr0.le)
    have h4 := hC.trans (pow_le_pow_left₀ hl.le hh.1 2)
    have h5 := mul_pos hK hp0
    have h6 := mul_pos ht hp0
    have h7 : |a.2.1| ≤ h^2/1000 := by linarith only [he,h4,h5,h6]
    have h8 : |a.2.2| ≤ h^2 := by linarith only [hz,h4,h5,h6,hK',hp0]
    have h9 : ‖a‖ ≤ h := box.mpr ⟨by rw [h0,abs_zero]; exact h1.le,by linarith,h8.trans h3⟩
    have hf : U.Fits a (8*h) := by
      unfold Room.Fits
      linarith only [h9,h2,mul_le_mul_of_nonneg_left h2 U.Lpos.le,hfit]
    exact ⟨⟨hs1,hf,h0,h7,h8⟩,by linarith only [hx,h3,h4,h5,h6,ht'',hp0],
      by linarith only [hy,h4,h5,h6,ht'',hp0]⟩
  · have hh : cost J.M*A = t/4 := by unfold A; field_simp
    rw [hl5,← mul_assoc,hh]
    linarith only [hgap _ ⟨le_rfl,hlr⟩,hneg,(abs_le.mp hz').1,mul_pos ht hp']
  · rw [hr5]
    unfold B
    linarith only [hgap _ ⟨hlr,le_rfl⟩,(abs_le.mp hz).1,(abs_le.mp hz').2,
      mul_pos ht hp',mul_pos ha hp']

end Closing

end Switching.Two
