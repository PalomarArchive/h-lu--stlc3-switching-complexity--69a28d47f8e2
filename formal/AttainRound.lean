module
public import MCSSStatementBase

public import AttainMesh

@[expose] public section

/-! Round the number of cells upwards. The extra cell consumes o(1)
of the scaled budget and can only reduce the main energy term. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


def gridCap (i : Kind) (ρ : ℝ) := (ρ^i.degree)⁻¹+(2*ρ)^i.degree
theorem grid_pos (i : Kind) (hρ : 0 < ρ) : 0 < gridCap i ρ := by unfold gridCap; positivity

theorem grid_scale (i : Kind) (hk : 4 ≤ k) (hR : 0 < R) :
    (R*R^(gamma k i))^i.degree = R^(k-1) := by
  rw [← Real.rpow_natCast R (k-1),← i.degree_scale hk,Real.rpow_mul_natCast hR.le,
    Real.rpow_add hR,Real.rpow_one]

theorem make_grid (i : Kind) (hk : 4 ≤ k) (hρ : 0 < ρ) (hR : 0 < R) (hd : 0 < d)
    (ha : ρ*d ≤ R*R^(gamma k i)) (hb : R*R^(gamma k i) ≤ 2*ρ*d) :
    Grid i k (gridCap i ρ) R d ∧ R^2*d^i.power ≤ (ρ^i.power)⁻¹*R^(2*k) := by
  have h₁ := pow_le_pow_left₀ (mul_pos hρ hd).le ha i.degree
  have h₂ := pow_le_pow_left₀ (by positivity) hb i.degree
  rw [grid_scale i hk hR,mul_pow] at h₁ h₂
  have h₃ : d^i.degree ≤ (ρ^i.degree)⁻¹*R^(k-1) := (le_inv_mul_iff₀ (by positivity)).mpr h₁
  have h₄ : Grid i k (gridCap i ρ) R d :=
    ⟨hd,h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)),
     h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))⟩
  have h₅ := pow_le_pow_left₀ (pow_pos hd _).le h₃ 2
  rw [← pow_mul,i.degree_power,mul_pow,inv_pow,← pow_mul,i.degree_power,← pow_mul] at h₅
  refine ⟨h₄,?_⟩
  rw [show 2*k = (k-1)*2+2 by omega,pow_add R]
  linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg R)]

theorem rounded (i : Kind) (hk : 4 ≤ k) (hρ : 0 < ρ) (hl : 0 < l) :
    ∀ᶠ R in 𝓝[>] 0, ∃ (n : ℕ) (d : ℝ),
      Grid i k (gridCap i ρ) R d ∧ (n:ℝ)*d = l*R ∧
      (n:ℝ)*R^(gamma k i) ≤ ρ*l+R^(gamma k i) ∧
      R^2*d^i.power ≤ (ρ^i.power)⁻¹*R^(2*k) := by
  filter_upwards [small_pos,(small_gamma hk i).eventually (gt_mem_nhds (mul_pos hρ hl))]
    with R hR ht
  let u := R^(gamma k i)
  have hu : 0 < u := Real.rpow_pos_of_pos hR _
  have hm : u ≤ ρ*l := ht.le
  let n := ⌈ρ*l/u⌉₊
  have h₁ : ρ*l ≤ (n:ℝ)*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have h₂ : (n:ℝ)*u ≤ ρ*l+u := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ ρ*l/u by positivity)).le hu.le
    rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] at h
    exact h
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left ((mul_pos hρ hl).trans_le h₁) hu.le
  let d := l*R/n
  have hd : 0 < d := by unfold d; positivity
  have he : (n:ℝ)*d = l*R := mul_div_cancel₀ _ hn.ne'
  have h₃ := congrArg (fun z => ρ*z) he
  have ha : ρ*d ≤ R*u := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₃,mul_le_mul_of_nonneg_right h₁ hR.le]
  have hb : R*u ≤ 2*ρ*d := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hR.le,mul_le_mul_of_nonneg_right hm hR.le]
  obtain ⟨hg,h₄⟩ := make_grid i hk hρ hR hd ha hb
  exact ⟨n,d,hg,he,h₂,h₄⟩

theorem Trip.finish_count (i : Kind) (w : Trip F i.allows a b) (h : w.On (Regular F)) :
    ∃ v : Trip F i.allows a b, v.time = w.time ∧ (v.len:ℝ) ≤ i.m*w.pieces i+1 := by
  cases i with
  | ends =>
    obtain ⟨v,ht,hl⟩ := w.efficient h
    refine ⟨v,ht,?_⟩
    change (v.len:ℝ) ≤ 2*(w.plus:ℝ)+1
    exact_mod_cast hl
  | interval =>
    refine ⟨w,rfl,?_⟩
    change (w.len:ℝ) ≤ 1*(w.len:ℝ)+1
    linarith

end Switching.Two
