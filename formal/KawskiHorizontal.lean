module
public import MCSSStatementBase

public import KawskiCell

@[expose] public section

/-! Prescribe the first three coordinates in a short fixed time.
The first two moments are adjusted independently before a final ramp. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

lemma swing (ha : 0 < A) (hd : 0 < d) (hb : |b| ≤ A*d) (y z : ℝ) :
    ∃ w, Move A (2*d) 0 y z 0 (y+b*d) (z+b^3*d/2) w := by
  have hh := (rise ha hd hb y z).join (fall ha hd hb y z)
  rw [← two_mul] at hh
  exact ⟨_,hh⟩

lemma third_coordinate (ha : 0 < A) (hd : 0 < d) (hb : 2*|b| ≤ A*d) (y : ℝ) :
    ∃ w, Move A (6*d) 0 y 0 0 y (-3*b^3*d) w := by
  obtain ⟨v,hv⟩ := swing (b := b) ha (d := 2*d) (by positivity)
    (by nlinarith [abs_nonneg b]) y 0
  obtain ⟨u,hu⟩ := swing (b := -2*b) ha hd (by simpa [abs_mul] using hb)
    (y+b*(2*d)) (0+b^3*(2*d)/2)
  exact ⟨v+u,by convert hv.join hu using 1 <;> ring⟩

lemma cube {R c : ℝ} (hR : 0 < R) (hc : |c| ≤ R^3) :
    ∃ b, |b| ≤ R ∧ b^3 = c := by
  have hn : (-R)^3 = -(R^3) := by ring
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc (f := fun r : ℝ => r^3)
    (show -R ≤ R by linarith) (by fun_prop) (show c ∈ Icc _ _ from by
      rw [hn]; exact abs_le.mp hc)
  exact ⟨b,abs_le.mpr hb,hb'⟩

theorem adjust (ha : 0 < A) (hd : 0 < d) (hx : |x| ≤ A*d)
    (hy : |(y-x*d/2)/(6*d)| ≤ A*d/2)
    (hz : |(z-x^3*d/4)/(-3*d)| ≤ (A*d/2)^3) :
    ∃ w, Move A (25*d) 0 0 0 x y z w := by
  obtain ⟨b,hb,hb'⟩ := cube (by positivity) hz
  let c := (y-x*d/2)/(6*d)
  have hc : 2*|c| ≤ A*d := by unfold c; linarith only [hy]
  obtain ⟨w,hw,_⟩ := cell (n := 1) (y := 0) ha hd hc le_rfl
    (by rw [abs_zero]; unfold level; positivity)
  obtain ⟨v,hv⟩ := third_coordinate (b := b) ha hd (by linarith only [hb]) (0+6*c*d)
  have hh := (hw.join hv).join (rise ha hd hx _ _)
  rw [show 18*d+6*d+d = 25*d by ring,
    show 0+6*c*d+x*d/2 = y by unfold c; field_simp; ring,
    show -3*b^3*d+x^3*d/4 = z by rw [hb']; field_simp; ring] at hh
  exact ⟨_,hh⟩

theorem horizontal (ha : 0 < A) (hd : 0 < d) :
    ∀ᶠ q : Four in 𝓝 0, ∃ w, Move A (25*d) 0 0 0 q.1 q.2.1 q.2.2.1 w := by
  have hh {r : ℝ} (hr : 0 < r) (f : Four → ℝ) (hf : Continuous f) (he : f 0 = 0) :
      ∀ᶠ q in 𝓝 0, |f q| ≤ r :=
    (hf.abs.continuousAt.eventually (gt_mem_nhds (by simpa [he] using hr))).mono
      fun _ h => le_of_lt h
  filter_upwards [hh (mul_pos ha hd) Prod.fst continuous_fst rfl,
    hh (show 0 < A*d/2 by positivity) (fun q => (q.2.1-q.1*d/2)/(6*d)) (by fun_prop) (by simp),
    hh (show 0 < (A*d/2)^3 by positivity) (fun q => (q.2.2.1-q.1^3*d/4)/(-3*d))
      (by fun_prop) (by simp)] with q hx hy hz
  exact adjust ha hd hx hy hz

end Switching.Access.Kawski
