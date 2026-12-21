module

public import AuxSeed.TwoMesh
public import AuxSeed.TwoObstruction

@[expose] public section

/-! Scale comparisons and integer rounding for the constructive upper bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

theorem small_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
theorem small_lt {a : ℝ} (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, r < a :=
  (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
theorem small_mul (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ r : ℝ in 𝓝[>] 0, C*r < ε := by
  have hc : Continuous (fun r : ℝ => C*r) := by fun_prop
  exact (hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simpa using h))).filter_mono
    nhdsWithin_le_nhds
theorem small_pow (C : ℝ) {ε : ℝ} (h : 0 < ε) {m n : ℕ} (hm : n < m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^m ≤ ε*r^n := by
  have hc : Continuous (fun r : ℝ => C*r^(m-n)) := by fun_prop
  have hh : C*(0:ℝ)^(m-n) < ε := by simpa [zero_pow (Nat.sub_pos_of_lt hm).ne'] using h
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^(m-n) < ε :=
    (hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  filter_upwards [small_pos,h1] with r hr hr'
  have ht := mul_le_mul_of_nonneg_right hr'.le (pow_nonneg hr.le n)
  rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hm.le] at ht

theorem small_power (C : ℝ) {ε : ℝ} (h : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, C*r^n ≤ ε := by simpa using small_pow C h hn

theorem sel_nat {z : ℝ} (hz : 1 ≤ z) :
    ∃ n : ℕ, 0 < n ∧ z ≤ n ∧ (n:ℝ) ≤ 2*z := by
  have h := Nat.le_ceil z
  have h' : (0:ℝ) < ⌈z⌉₊ := by linarith
  exact ⟨⌈z⌉₊,by exact_mod_cast h',h,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]⟩

theorem sel_linear {B r : ℝ} (hb : 1 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (p : ℕ) :
    ∃ n : ℕ, 0 < n ∧ B ≤ (n:ℝ)*r^p ∧ (n:ℝ)^2*r^(2*p) ≤ (2*B)^2 := by
  have hp : 1 ≤ B/r^p := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (pow_le_one₀ hr.le hr' (n := p)).trans hb)
  obtain ⟨n,hn,h1,h2⟩ := sel_nat hp
  have hh : (n:ℝ)*r^p ≤ 2*B := (le_div_iff₀ (by positivity)).mp (by rwa [mul_div_assoc])
  refine ⟨n,hn,(div_le_iff₀ (by positivity)).mp h1,?_⟩
  rw [mul_comm 2 p,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem sel_quadratic {B r : ℝ} (hb : 1 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (p : ℕ) :
    ∃ n : ℕ, 0 < n ∧ B ≤ (n:ℝ)^2*r^p ∧ (n:ℝ)^4*r^(2*p) ≤ (4*B)^2 := by
  have hp : 1 ≤ B/r^p := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (pow_le_one₀ hr.le hr' (n := p)).trans hb)
  have hz := Real.sq_sqrt (show 0 ≤ B/r^p by linarith)
  have hs : 1 ≤ Real.sqrt (B/r^p) := by nlinarith [Real.sqrt_nonneg (B/r^p)]
  obtain ⟨n,hn,h1,h2⟩ := sel_nat hs
  have h3 : (n:ℝ)^2 ≤ 4*B/r^p := by
    rw [mul_div_assoc]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h2 2,hz]
  have h4 : B/r^p ≤ (n:ℝ)^2 := hz ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  refine ⟨n,hn,(div_le_iff₀ (by positivity)).mp h4,?_⟩
  have h5 := (le_div_iff₀ (by positivity)).mp h3
  rw [mul_comm 2 p,pow_mul,show 4 = 2*2 by rfl,pow_mul (n:ℝ),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h5 _

def Fine (i : Kind) (L R ε : ℝ) (k n : ℕ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ R/n → i.bias L d*(4*R)+i.swing R d ≤ ε*R^k

theorem fine_mesh (i : Kind) (hk : 4 ≤ k) {L ε : ℝ} (hL : 0 < L)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)^i.power*R^(timePower k i) ≤ K ∧ Fine i L R ε k n := by
  let B := (16*L+144)/ε
  have hB : 1 ≤ B := (le_div_iff₀ he).mpr (by linarith)
  have hB0 : 0 < B := by linarith
  have hB' : B*ε = 16*L+144 := div_mul_cancel₀ _ he.ne'
  refine ⟨(4*B)^2,by positivity,?_⟩
  intro R hr hr'
  cases i with
  | ends =>
    obtain ⟨n,hn,h1,h2⟩ := sel_linear hB hr hr' (k-2)
    have htp : timePower k .ends = 2*(k-2) := by simp only [timePower,Kind.power]; omega
    refine ⟨n,hn,by rw [htp]; exact h2.trans (by gcongr; linarith),?_⟩
    intro d hd hd'
    have hn' : (0:ℝ) < n := by positivity
    have h3 := (le_div_iff₀ hn').mp hd'
    have h4 : (16*L+24)*R^2 ≤ ε*(n:ℝ)*R^k := by
      have h5 := mul_le_mul_of_nonneg_right (show 16*L+24 ≤ ε*(n:ℝ)*R^(k-2) by
        linarith only [mul_le_mul_of_nonneg_left h1 he.le,hB']) (sq_nonneg R)
      rwa [mul_assoc _ (R^(k-2)),← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ k)] at h5
    apply le_of_mul_le_mul_left _ hn'
    simp only [Kind.bias,Kind.swing]
    linarith only [h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (16*L+24)*R by positivity)]
  | interval =>
    obtain ⟨n,hn,h1,h2⟩ := sel_quadratic hB hr hr' (k-3)
    have htp : timePower k .interval = 2*(k-3) := by simp only [timePower,Kind.power]; omega
    refine ⟨n,hn,by rw [htp]; exact h2,?_⟩
    intro d hd hd'
    have hn' : (0:ℝ) < n := by positivity
    have h3 := pow_le_pow_left₀ (mul_nonneg hd hn'.le) ((le_div_iff₀ hn').mp hd') 2
    have h4 : 120*R^3 ≤ ε*(n:ℝ)^2*R^k := by
      have h5 := mul_le_mul_of_nonneg_right (show 120 ≤ ε*(n:ℝ)^2*R^(k-3) by
        linarith only [mul_le_mul_of_nonneg_left h1 he.le,hB',hL]) (pow_nonneg hr.le 3)
      rwa [mul_assoc _ (R^(k-3)),← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ k)] at h5
    apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
    simp only [Kind.bias,Kind.swing]
    linarith only [h4,mul_le_mul_of_nonneg_left h3 hr.le]

end ProofSeedSwitching.Two
