module
public import MCSSStatementBase

public import TwoCalculus

@[expose] public section

/-! Two-dimensional intermediate value theorem on rectangles. A fine grid
has zero circulation in each cell missing one of the two sign changes.
The four boundary conditions force total circulation one. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

namespace Rectangle

private def bit (x : ℝ) : ℤ := if x > 0 then 1 else 0

private theorem bit_eq {x y ε : ℝ} (hx : ε ≤ |x|) (hy : dist x y < ε) :
    bit y = bit x := by
  rw [Real.dist_eq,abs_lt] at hy
  rw [le_abs] at hx
  unfold bit
  rcases hx with h|h
  · rw [ite_eq_left (show y > 0 by linarith),ite_eq_left (show x > 0 by linarith)]
  · rw [ite_eq_right (show ¬ y > 0 by linarith),ite_eq_right (show ¬ x > 0 by linarith)]

private theorem grid (f g : ℕ → ℕ → ℤ) (n : ℕ)
    (hl : ∀ j ≤ n, f 0 j = 0) (hr : ∀ j ≤ n, f n j = 1)
    (hb : ∀ i ≤ n, g i 0 = 0) (ht : ∀ i ≤ n, g i n = 1)
    (hc : ∀ i < n, ∀ j < n,
      (f (i+1) j = f i j ∧ f i (j+1) = f i j ∧ f (i+1) (j+1) = f i j) ∨
      (g (i+1) j = g i j ∧ g i (j+1) = g i j)) : False := by
  let H := fun i j => g i j * (f (i+1) j - f i j)
  let V := fun i j => g i j * (f i (j+1) - f i j)
  have cell (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      H i (j+1) - H i j = V (i+1) j - V i j := by
    unfold H V
    rcases hc i hi j hj with ⟨h1,h2,h3⟩|⟨h1,h2⟩
    · simp [h1,h2,h3]
    · rw [h1,h2]; ring
  have row (j : ℕ) (hj : j ≤ n) : ∑ i ∈ Finset.range n, H i j = 0 := by
    induction j with
    | zero =>
      exact Finset.sum_eq_zero fun i hi => by
        unfold H
        rw [show g i 0 = 0 from hb i (Finset.mem_range.mp hi).le,zero_mul]
    | succ j ih =>
      apply (sub_eq_zero.mp ?_).trans (ih (by omega))
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ i ∈ Finset.range n, (V (i+1) j - V i j) :=
          Finset.sum_congr rfl fun i hi => cell i (Finset.mem_range.mp hi) j hj
        _ = V n j - V 0 j := Finset.sum_range_sub (fun i => V i j) n
        _ = 0 := by
          unfold V
          rw [hr _ hj,hr _ (by omega),hl _ hj,hl _ (by omega)]
          ring
  have top : ∑ i ∈ Finset.range n, H i n = 1 := by
    calc
      _ = ∑ i ∈ Finset.range n, (f (i+1) n - f i n) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold H
        rw [ht i (Finset.mem_range.mp hi).le,one_mul]
      _ = f n n - f 0 n := Finset.sum_range_sub (fun i => f i n) n
      _ = 1 := by rw [hr _ le_rfl,hl _ le_rfl,sub_zero]
  exact zero_ne_one ((row n le_rfl).symm.trans top)

private def coord (a b : ℝ) (n i : ℕ) := a + (b-a)/n*i

private theorem coord_start (a b : ℝ) (n : ℕ) : coord a b n 0 = a := by simp [coord]

private theorem coord_end (a b : ℝ) {n : ℕ} (hn : 0 < (n:ℝ)) :
    coord a b n n = b := by
  unfold coord
  rw [div_mul_cancel₀ _ hn.ne']; ring

private theorem coord_mem {a b : ℝ} (hab : a ≤ b) {n i : ℕ} (hn : 0 < (n:ℝ))
    (hi : i ≤ n) : coord a b n i ∈ Icc a b := by
  have hc : 0 ≤ (b-a)/n := div_nonneg (sub_nonneg.mpr hab) hn.le
  refine ⟨le_add_of_nonneg_right (by positivity : 0 ≤ (b-a)/n*i),?_⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi : (i:ℝ) ≤ n) hc)).trans_eq (coord_end a b hn)

private theorem coord_dist {a b δ : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < (n:ℝ))
    (hd : b-a < δ*n) (i : ℕ) :
    dist (coord a b n i) (coord a b n (i+1)) < δ := by
  rw [dist_comm,Real.dist_eq,coord,coord,Nat.cast_add,Nat.cast_one,
    show a + (b-a)/n*((i:ℝ)+1) - (a+(b-a)/n*i) = (b-a)/n by ring,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hn.le)]
  exact (div_lt_iff₀ hn).mpr hd

theorem miranda {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hl : ∀ y ∈ Icc c d, f (a,y) < 0) (hr : ∀ y ∈ Icc c d, 0 < f (b,y))
    (hb : ∀ x ∈ Icc a b, g (x,c) < 0) (ht : ∀ x ∈ Icc a b, 0 < g (x,d)) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, f p = 0 ∧ g p = 0 := by
  by_contra hnz
  let S := Icc a b ×ˢ Icc c d
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn ⟨(a,c),⟨le_rfl,hab⟩,⟨le_rfl,hcd⟩⟩
    (hf.abs.add hg.abs)
  let ε := (|f p|+|g p|)/2
  have he : 0 < ε := by
    by_contra! h
    unfold ε at h
    exact hnz ⟨p,hp,abs_eq_zero.mp (by linarith [abs_nonneg (f p),abs_nonneg (g p)]),
      abs_eq_zero.mp (by linarith [abs_nonneg (f p),abs_nonneg (g p)])⟩
  obtain ⟨r,hr',hf'⟩ := uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨s,hs',hg'⟩ := uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hg) ε he
  let δ := min r s
  have hd : 0 < δ := lt_min hr' hs'
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a+(d-c))/δ)
  have hn0 : 0 < (n:ℝ) :=
    lt_of_le_of_lt (div_nonneg (add_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)) hd.le) hn
  have hn' := (div_lt_iff₀ hd).mp hn
  let z := fun i j => (coord a b n i,coord c d n j)
  have hz (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) : z i j ∈ S :=
    ⟨coord_mem hab hn0 hi,coord_mem hcd hn0 hj⟩
  apply grid (fun i j => bit (f (z i j))) (fun i j => bit (g (z i j))) n
  · intro j hj
    simp only [z,coord_start,bit,ite_eq_right (not_lt.mpr (hl _ (coord_mem hcd hn0 hj)).le)]
  · intro j hj
    simp only [z,coord_end _ _ hn0,bit,ite_eq_left (hr _ (coord_mem hcd hn0 hj))]
  · intro i hi
    simp only [z,coord_start,bit,ite_eq_right (not_lt.mpr (hb _ (coord_mem hab hn0 hi)).le)]
  · intro i hi
    simp only [z,coord_end _ _ hn0,bit,ite_eq_left (ht _ (coord_mem hab hn0 hi))]
  · intro i hi j hj
    have hi' := coord_dist hab hn0 (show b-a < δ*n by linarith) i
    have hj' := coord_dist hcd hn0 (show d-c < δ*n by linarith) j
    have h1 : dist (z i j) (z (i+1) j) < δ := by
      rw [Prod.dist_eq]; exact max_lt hi' (by simpa [z] using hd)
    have h2 : dist (z i j) (z i (j+1)) < δ := by
      rw [Prod.dist_eq]; exact max_lt (by simpa [z] using hd) hj'
    have h3 : dist (z i j) (z (i+1) (j+1)) < δ := by
      rw [Prod.dist_eq]; exact max_lt hi' hj'
    have hq := hz i hi.le j hj.le
    rcases le_or_gt ε |f (z i j)| with hx|hx
    · have hf1 := hf' _ hq
      exact Or.inl ⟨bit_eq hx (hf1 _ (hz _ hi _ hj.le) (h1.trans_le (min_le_left _ _))),
        bit_eq hx (hf1 _ (hz _ hi.le _ hj) (h2.trans_le (min_le_left _ _))),
        bit_eq hx (hf1 _ (hz _ hi _ hj) (h3.trans_le (min_le_left _ _)))⟩
    · have hm : |f p|+|g p| ≤ |f (z i j)|+|g (z i j)| := hmin hq
      have hy : ε ≤ |g (z i j)| := by unfold ε at *; linarith only [hm,hx]
      have hg1 := hg' _ hq
      exact Or.inr ⟨bit_eq hy (hg1 _ (hz _ hi _ hj.le) (h1.trans_le (min_le_right _ _))),
        bit_eq hy (hg1 _ (hz _ hi.le _ hj) (h2.trans_le (min_le_right _ _)))⟩

end Rectangle

end Switching.Two
