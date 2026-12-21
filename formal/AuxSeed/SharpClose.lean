module

public import AuxSeed.SharpClock
public import AuxSeed.TwoFill
public import AuxSeed.SwitchGeometry

@[expose] public section

/-! A sharp closing lemma. In fifth-root units the initial transverse
error can be a small fixed multiple of σ². Three positive pieces cover
any prescribed strict fraction of the full depth σ⁵. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}

namespace Closing

theorem fifth_labels (U : Room J) (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ σ in 𝓝[>] 0,
      ∀ a b : State, a.1 = 0 → |a.2.1| ≤ c*σ^2 → a.2.2 = -σ^5 →
      ‖b‖ ≤ (1-ε)*σ^5 → ∃ w : Trip F i.allows a b, w.labels = [1,-1,1] ∧ w.time ≤ D*σ := by
  have hm := J.Mpos
  have hp := cost_pos J
  obtain ⟨l,hl,hl5⟩ := root5 (show 0 < ε/(4*cost J.M) by positivity)
  obtain ⟨r,hr,hr5⟩ := root5 (show 0 < l^5+150000000 by positivity)
  have hlr : l ≤ r := (pow_le_pow_iff_left₀ hl.le hr.le (by decide : 5 ≠ 0)).mp (by linarith)
  let c := l^2/1000
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,8*r,hc,by positivity,?_⟩
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (small J)
  filter_upwards [small_pos,small_mul r hs,small_mul r (by norm_num : (0:ℝ) < 1),
    small_mul ((1+8*U.L)*r) U.pos,small_mul (48*J.M*r) (show 0 < ε/4 by positivity),
    small_pow 1 hc (by decide : 2 < 5)] with σ hσ h1 h2 h3 h4 h5 a b hx hy hz hb
  rw [one_mul] at h5
  have h6 := pow_pos hσ 5
  have h7 : ‖b‖ ≤ σ^5 := hb.trans (mul_le_of_le_one_left h6.le (by linarith))
  have h8 := abs_le.mp (box.mp hb).2.2
  have h9 : |a.2.2| = σ^5 := by rw [hz,abs_neg,abs_of_pos h6]
  have h10 := mul_le_mul_of_nonneg_right hlr hσ.le
  have h11 := mul_le_mul_of_nonneg_right h4.le h6.le
  have h12 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h10 hm.le) h6.le
  have hgap : Bracket U a b (l*σ) (r*σ) := by
    refine ⟨h10,?_,?_,?_⟩
    · intro h hh
      have hh0 := mul_pos hl hσ
      have hh1 := hh0.trans_le hh.1
      have hh2 : h ≤ 1 := hh.2.trans h2.le
      have hsmall : Small J h := hs' ⟨hh1,hh.2.trans h1.le⟩
      have hsq : c*σ^2 ≤ h^2/1000 := by
        unfold c
        linarith only [pow_le_pow_left₀ hh0.le hh.1 2]
      have hsq' : h^2 ≤ h := by simpa [pow_two] using mul_le_of_le_one_right hh1.le hh2
      have ha : ‖a‖ ≤ h := box.mpr ⟨by rw [hx,abs_zero]; exact hh1.le,by linarith,
        by linarith⟩
      have hf : U.Fits a (8*h) := by
        unfold Room.Fits
        linarith only [ha,mul_le_mul_of_nonneg_left hh.2 U.Lpos.le,hh.2,h3]
      obtain ⟨hb1,hb2,_⟩ := box.mp h7
      exact ⟨⟨hsmall,hf,hx,hy.trans hsq,by linarith⟩,by linarith,by linarith⟩
    · have hh' : cost J.M*l^5 = ε/4 := by rw [hl5]; field_simp
      rw [h9,hz,mul_pow,← mul_assoc,hh']
      linarith only [h11,h12,h8.1,mul_pos he h6]
    · rw [h9,hz,mul_pow,hr5]
      linarith only [h11,h8.2,mul_pos he h6,h6,mul_pos (pow_pos hl 5) h6]
  obtain ⟨w,hw,ht⟩ := hgap.fill_labels i
  exact ⟨w,hw,by linarith⟩

theorem fifth (U : Room J) (i : Kind) (he : 0 < ε) (he' : ε < 1) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ σ in 𝓝[>] 0,
      ∀ a b : State, a.1 = 0 → |a.2.1| ≤ c*σ^2 → a.2.2 = -σ^5 →
      ‖b‖ ≤ (1-ε)*σ^5 → ∃ w : Trip F i.allows a b, w.len = 3 ∧ w.time ≤ D*σ := by
  obtain ⟨c,D,hc,hD,h⟩ := fifth_labels U i he he'
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with σ hσ a b hx hy hz hb
  obtain ⟨w,hl,ht⟩ := hσ a b hx hy hz hb
  exact ⟨w,by rw [← Trip.labels_length,hl]; rfl,ht⟩

theorem original_labels {H : Chart G F} (U : Room J) (i : Kind) (ht : Tangent H.out)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ σ in 𝓝[>] 0,
      ∀ a b : State, a.1 = 0 → |a.2.1| ≤ c*σ^2 → a.2.2 = -σ^5 →
      b ∈ euclidean ((1-ε)*σ^5) →
      ∃ w : Trip F i.allows a (H.out b), w.labels = [1,-1,1] ∧ w.time ≤ D*σ := by
  have hp := half_pos he
  obtain ⟨s,hs,hb⟩ := H.small_ball ht (show 1 < 1+ε/2 by linarith)
  obtain ⟨c,D,hc,hD,hw⟩ := fifth_labels U i hp (by linarith)
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [small_pos,hw,small_power (1-ε) hs (by decide : 0 < 5)]
    with σ hσ h1 h2 a b hx hy hz h
  have h3 := euclidean_box (mul_pos (sub_pos.mpr he') (pow_pos hσ _)) h
  apply h1 a _ hx hy hz
  apply (hb b (h3.trans h2)).trans
  apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1+ε/2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (pow_nonneg hσ.le 5)

theorem original {H : Chart G F} (U : Room J) (i : Kind) (ht : Tangent H.out)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ σ in 𝓝[>] 0,
      ∀ a b : State, a.1 = 0 → |a.2.1| ≤ c*σ^2 → a.2.2 = -σ^5 →
      b ∈ euclidean ((1-ε)*σ^5) →
      ∃ w : Trip F i.allows a (H.out b), w.len = 3 ∧ w.time ≤ D*σ := by
  obtain ⟨c,D,hc,hD,h⟩ := original_labels U i ht he he'
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with σ hσ a b hx hy hz hb
  obtain ⟨w,hl,ht⟩ := hσ a b hx hy hz hb
  exact ⟨w,by rw [← Trip.labels_length,hl]; rfl,ht⟩
end Closing

end ProofSeedSwitching.Two
