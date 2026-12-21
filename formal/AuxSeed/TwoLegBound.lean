module

public import AuxSeed.TwoBand

@[expose] public section

/-! One estimate valid for both alphabets. The integer power p = 2 or 4
is one less than the local cost exponent j in the article. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

inductive Kind where
  | ends
  | interval

namespace Kind
def allows : Kind → Alphabet
  | ends => End
  | interval => PC

def power : Kind → ℕ
  | ends => 2
  | interval => 4

theorem pc (i : Kind) {u : ℝ} (hu : i.allows u) : PC u := by
  cases i
  · exact end_pc hu
  · exact hu

theorem end_ok (i : Kind) {u : ℝ} (hu : End u) : i.allows u := by
  cases i
  · exact hu
  · exact end_pc hu

theorem exp (i : Kind) : i.power = 2 ∨ i.power = 4 := by
  cases i <;> simp [power]
end Kind

namespace Shape
variable (J : Shape F k)

theorem band_gain {s : Leg F u a b} (hu : PC u) (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {r ℓ L : ℝ} (hr : r ≤ 1) (hx : s.On (fun q => |q.1| ≤ r))
    (hw : s.On (fun q => |q.2.2| ≤ r^(2*k))) (ht : J.M*s.h ≤ 1)
    (hℓ : ℓ = u*s.h) (hp : 0 < u) (hl : ℓ ≤ L) (hl' : L ≤ 1)
    (hg : L = ℓ ∨ u = 1) :
    (max |a.1| |b.1|)^2 * L^2 * ℓ^3 ≤ 10^34 * (b.2.2-a.2.2+3*(J.M*r^(2*k))*s.h) := by
  let R := max |a.1| |b.1|
  have hpos : 0 < ℓ := hℓ.symm ▸ mul_pos hp s.pos
  have hlp := hpos.trans_le hl
  have hrp : 0 ≤ r := (abs_nonneg _).trans hx.left
  have hR : R ≤ r := max_le hx.left hx.right
  have hR0 : 0 ≤ R := le_max_of_le_left (abs_nonneg _)
  have hR' : ℓ ≤ 2*R := by
    have ha : |a.1| ≤ R := le_max_left _ _
    have hc : |b.1| ≤ R := le_max_right _ _
    linarith [le_abs_self b.1,neg_le_abs a.1,J.ray_end hu hs]
  obtain ⟨l,h0,h1,h2,h3⟩ := J.band_center hu hs hℓ hp hl' hg
  let σ := orient (s.g l).1 * orient (J.v (s.g l).1-u)
  have hσ : |σ| = 1 := by simp [σ,abs_mul]
  have hm := J.Mpos
  have hle : R*L/1000000 ≤ 1 := by
    linarith [mul_le_of_le_one_right hR0 hl']
  have ht' : J.M*(ℓ/1000000) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (show ℓ/1000000 ≤ s.h by linarith) hm.le]
  have he (t : ℝ) (ht : t ∈ Ioo l (l+ℓ/1000000)) :
      R*L/1000000-J.M*|(s.g t).2.1| - J.M*r^(2*k) ≤ σ*(act F u (s.g t)).2.1 := by
    have ht' := Ioo_subset_Icc_self ((Ioo_subset_Ioo h0 h1) ht)
    have hh := J.horiz _ hu _ (hs _ ht')
    have hh' := J.band_sign hu hs hp hl hR' h0 h1 h2 h3 ht
    have hq := neg_le_abs (σ*((act F u (s.g t)).2.1-
      (s.g t).1*J.B (s.g t).1*(J.v (s.g t).1-u)))
    rw [abs_mul,hσ,one_mul,mul_sub] at hq
    unfold σ at hq ⊢
    unfold R at *
    linarith only [hh,hh',hq,mul_le_mul_of_nonneg_left (hw t ht') hm.le]
  have hz : s.On (fun q => q.2.1^2/16-2*(J.M*r^(2*k)) ≤ (act F u q).2.2) := by
    intro t h
    have hwp : 1/2 ≤ wt u := by unfold wt; linarith
    linarith only [J.uniform_floor _ (hs t h) (hx t h) (hw t h) hu,
      mul_le_mul_of_nonneg_right hwp (sq_nonneg (s.g t).2.1)]
  have h := Cost.window h0 h1 (by positivity) (by linarith) hm.le ht' (by positivity)
    hle (by positivity) hσ he hz
  change R^2*L^2*ℓ^3 ≤ _
  linarith only [h]

theorem increasing_gain (i : Kind) {s : Leg F u a b} (hu : i.allows u)
    (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {r : ℝ} (hr : r ≤ 1) (hx : s.On (fun q => |q.1| ≤ r))
    (hw : s.On (fun q => |q.2.2| ≤ r^(2*k))) (ht : J.M*s.h ≤ 1) (ht' : s.h ≤ 1)
    (hp : 0 < u) :
    (max |a.1| |b.1|)^2 * (b.1-a.1)^(i.power+1) ≤
      10^34 * (b.2.2-a.2.2+3*(J.M*r^(2*k))*s.h) := by
  have hpc := i.pc hu
  have hℓ : b.1-a.1 = u*s.h := by linarith [J.ray_end hpc hs]
  have hl : b.1-a.1 ≤ 1 := by rw [hℓ]; exact (mul_le_of_le_one_left s.pos.le hpc.2).trans ht'
  cases i with
  | ends =>
    have hg : u = 1 := by rcases (show End u from hu) with h|h <;> linarith
    simpa only [Kind.power,one_pow,mul_one] using J.band_gain hpc hs hr hx hw ht hℓ hp hl le_rfl (Or.inr hg)
  | interval =>
    have h := J.band_gain hpc hs hr hx hw ht hℓ hp le_rfl hl (Or.inl rfl)
    rw [mul_assoc,← pow_add] at h
    exact h

theorem cubic {x y R : ℝ} (hy : x ≤ y) (ha : |x| ≤ R) (hb : |y| ≤ R) :
    y^3-x^3 ≤ 3*R^2*(y-x) := by
  have h1 := sq_le_sq.mpr (ha.trans (le_abs_self R))
  have h2 := sq_le_sq.mpr (hb.trans (le_abs_self R))
  have h3 : y^2+y*x+x^2 ≤ 3*R^2 := by nlinarith [sq_nonneg (x-y)]
  linarith only [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hy)]

theorem leg_support (i : Kind) {s : Leg F u a b} (hu : i.allows u)
    (hs : s.On (fun q => ‖q‖ ≤ J.r))
    {r d : ℝ} (hr : r ≤ 1) (hx : s.On (fun q => |q.1| ≤ r))
    (hw : s.On (fun q => |q.2.2| ≤ r^(2*k))) (ht : J.M*s.h ≤ 1) (ht' : s.h ≤ 1)
    (hl : 0 ≤ d) :
    d^i.power*(b.1^3-a.1^3) ≤
      3*10^34*(b.2.2-a.2.2+3*(J.M*r^(2*k))*s.h) + 3*r^2*d^(i.power+1) := by
  have hpc := i.pc hu
  have hp := J.Mpos
  have h0 : 0 ≤ r := (abs_nonneg _).trans hx.left
  have hq : 0 ≤ b.2.2-a.2.2+3*(J.M*r^(2*k))*s.h := by
    have hz : s.On (fun q => -3*(J.M*r^(2*k)) ≤ (act F u q).2.2) := by
      intro t ht
      have hwt := (wt_mem hpc).1
      linarith only [J.uniform_floor _ (hs _ ht) (hx _ ht) (hw _ ht) hpc,
        show 0 ≤ wt u*(s.g t).2.1^2 by positivity,show 0 ≤ J.M*r^(2*k) by positivity]
    linarith only [Leg.endpoint_lower hz]
  by_cases hab : b.1 ≤ a.1
  · have hc : b.1^3 ≤ a.1^3 := (show Odd 3 by decide).strictMono_pow.monotone hab
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc)).trans (by positivity)
  have ha := (not_le.mp hab).le
  by_cases hb : b.1-a.1 ≤ d
  · have hh := (cubic ha hx.left hx.right).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [pow_succ d]
    linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hl i.power),hq]
  have hu' : 0 < u := by
    by_contra! h
    linarith [J.ray_end hpc hs,mul_nonpos_of_nonpos_of_nonneg h s.pos.le]
  have H := J.increasing_gain i hu hs hr hx hw ht ht' hu'
  let R := max |a.1| |b.1|
  have hh := cubic ha (le_max_left |a.1| |b.1|) (le_max_right |a.1| |b.1|)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (not_le.mp hb).le i.power)
    (mul_nonneg (sq_nonneg R) (sub_nonneg.mpr ha))
  rw [pow_succ (b.1-a.1)] at H
  unfold R at hm
  linarith only [H,hm,mul_le_mul_of_nonneg_left hh (pow_nonneg hl i.power),
    show 0 ≤ r^2 * d^(i.power+1) by positivity]

end Shape

end ProofSeedSwitching.Two
