module
public import MCSSStatementBase

public import FourRankCorrection
public import TwoScale

@[expose] public section

/-! Compactness of the vertical segment yields a common time bound
for the four-piece correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C s a₀ b₀ : ℝ} {F : State → State} {p : State}


def joint (v : ℝ × State) : ℝ × State := (v.1,block v.1 v.2)

theorem block_open (hs : 0 < s) :
    Filter.map joint (𝓝 (0,base s)) = 𝓝 ((0:ℝ),block 0 (base s)) := by
  let u : ℝ × State := (0,base s)
  let f := fun q : ℝ × State => block q.1 q.2
  let B := fderiv ℝ f u
  let I := ContinuousLinearMap.inr ℝ ℝ State
  let L := (ContinuousLinearMap.fst ℝ ℝ State).prod B
  have hf : HasStrictFDerivAt f B u := block_smooth.hasStrictFDerivAt (by simp)
  have h₂ : ∀ v : State, B (0,v) = J (block 0) s v := by
    have hd : HasFDerivAt (block 0) (B.comp I) (base s) :=
      hf.hasFDerivAt.comp (base s) I.hasFDerivAt
    exact fun v => congrArg (fun A : State →L[ℝ] State => A v) hd.fderiv.symm
  have h₁ : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,v⟩ hv
    change (x,B (x,v)) = (0,0) at hv
    obtain ⟨rfl,h'⟩ := Prod.mk.inj hv
    rw [h₂] at h'
    have hh := (block_rank hs).rank.1 (h'.trans (map_zero _).symm)
    rw [hh]
    rfl
  have hh := LinearMap.ker_eq_bot.mp h₁
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hh,LinearMap.injective_iff_surjective.mp hh⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt joint A.toContinuousLinearMap u := hasStrictFDerivAt_fst.prodMk hf
  exact hd.map_nhds_eq_of_equiv

theorem local_block (hw : -1 < z) (hw' : z ≤ 1) :
    ∀ᶠ q in 𝓝 ((0:ℝ),((0,0,z):State)), ∃ p, Positive (tail p) ∧
      duration (tail p) < 4 ∧ block q.1 p = q.2 := by
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, 0 < s ∧ s^3 = (1+z)/16 :=
    ⟨_,Real.rpow_pos_of_pos (by linarith only [hw]) _,
      Real.rpow_inv_natCast_pow (by linarith only [hw]) (by decide)⟩
  have h₀ : s < 1 := (pow_lt_pow_iff_left₀ hs.le one_pos.le (by decide : 3 ≠ 0)).mp
    (by linarith only [hs',hw'])
  have he : block 0 (base s) = (0,0,z) := by
    rw [block_value,hs']
    simp only [Prod.mk.injEq,true_and]
    ring
  rw [← he,← block_open hs,eventually_map]
  let u : ℝ × State := (0,base s)
  have h₁ : ∀ᶠ p in 𝓝 u, 0 < p.2.2.2+p.2.1 :=
    (isOpen_lt continuous_const (continuous_snd.snd.snd.add continuous_snd.fst)).mem_nhds
      (by simpa [u,base] using hs)
  have h₂ : ∀ᶠ p in 𝓝 u, 0 < p.2.2.2+p.2.2.1 :=
    (isOpen_lt continuous_const (continuous_snd.snd.snd.add continuous_snd.snd.fst)).mem_nhds
      (by simpa [u,base] using hs)
  have h₃ : ∀ᶠ p in 𝓝 u, 0 < p.2.2.2 :=
    (isOpen_lt continuous_const continuous_snd.snd.snd).mem_nhds hs
  have h₄ : ∀ᶠ p in 𝓝 u, duration (tail p.2) < 4 :=
    (isOpen_lt (show Continuous (fun p : ℝ × State => duration (tail p.2)) by
      simp only [tail,duration]; fun_prop) continuous_const).mem_nhds (by
        simp [u,tail,duration,base]; linarith)
  filter_upwards [h₁,h₂,h₃,h₄] with p h₁ h₂ h₃ h₄
  exact ⟨p.2,by simp [tail,Positive,h₁,h₂,h₃],h₄,rfl⟩


theorem block_tube {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ X Y W : ℝ, |σ| ≤ δ → |X| ≤ δ → |Y| ≤ δ →
      W ∈ Icc (-1+ε) 1 → ∃ p, Positive (tail p) ∧ duration (tail p) < 4 ∧
        block σ p = (X,Y,W) := by
  let P := fun (v : State) (w : ℝ) => ∃ p, Positive (tail p) ∧ duration (tail p) < 4 ∧
        block v.1 p = (v.2.1,v.2.2,w)
  have h : ∀ᶠ v in 𝓝 (0:State), ∀ w ∈ Icc (-1+ε) 1, P v w := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w hw
    let V := fun q : State × ℝ => (q.1.1,q.1.2.1,q.1.2.2,q.2)
    have ht : Tendsto V (𝓝 (0,w)) (𝓝 ((0:ℝ),((0,0,w):State))) :=
      ((show Continuous V by unfold V; fun_prop).continuousAt (x := (0,w))).tendsto
    exact ht.eventually (local_block (by linarith only [hw.1,he]) hw.2)
  obtain ⟨δ,hδ,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro σ X Y W hσ hX hY hW
  have hh' : ‖(σ,X,Y)‖ ≤ δ := by simp [Prod.norm_def,hσ,hX,hY]
  exact hh (mem_closedBall_zero_iff.mpr hh') W hW

theorem correct {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ q ∈ euclidean ((1-ε)*σ^3), ∃ w : Word,
      Positive w ∧ w.length = 4 ∧ duration w < 4*σ ∧ run w (0,0,-σ^3) = q := by
  obtain ⟨δ,hδ,hh⟩ := block_tube he
  filter_upwards [Two.small_pos,Two.small_lt hδ,Two.small_power 1 hδ (by decide : 0 < 2)]
    with σ hσ hσ' hd q hq
  have hp := pow_pos hσ 3
  have hq' := euclidean_box (mul_pos (sub_pos.mpr he') hp) hq
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,max_le_iff] at hq'
  have h₀ : (1-ε)*σ^3 ≤ δ*σ := by
    apply (mul_le_of_le_one_left hp.le (by linarith : 1-ε ≤ 1)).trans
    linarith only [mul_le_mul_of_nonneg_right hd hσ.le]
  have h₁ : |q.1/σ| ≤ δ := by
    rw [abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
    exact hq'.1.trans h₀
  have h₂ : |q.2.1/σ| ≤ δ := by
    rw [abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
    exact hq'.2.1.trans h₀
  have h₃ : |q.2.2/σ^3| ≤ 1-ε := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hq'.2.2
  obtain ⟨p,hw,hT,hb⟩ := hh σ _ _ _ (by rw [abs_of_pos hσ]; exact hσ'.le) h₁ h₂
    (show q.2.2/σ^3 ∈ Icc (-1+ε) 1 by
      rw [abs_le] at h₃
      constructor <;> linarith)
  refine ⟨scale σ (tail p),scale_pos hσ hw,by simp [tail],?_,?_⟩
  · rw [scale_time,mul_comm]
    exact mul_lt_mul_of_pos_right hT hσ
  rw [block_scale,hb]
  ext <;> simp [zoom] <;> field_simp

end Rank

end Switching.Four
