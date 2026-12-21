module
public import MCSSStatementBase

public import AttainRate

@[expose] public section

/-! A fixed subinterval on either arm with prescribed constant cell density. -/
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
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


theorem Rate.block (A : Jet J) (i : Kind) (hρ : 0 < ρ)
    (hxy : x < y) (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hs : y ≤ 0 ∨ 0 ≤ x) (hr : r ≤ 1) :
    Rate A i x y (i.m*ρ*(y-x)) (A.initialCost i*r^2*(y-x)/ρ^i.power) := by
  let l := y-x
  have hl : 0 < l := sub_pos.mpr hxy
  have hl₁ : l ≤ 1 := by
    unfold l
    rw [abs_le] at hx hy
    rcases hs with hs|hs <;> linarith
  let H := gridCap i ρ
  have hH : 0 < H := grid_pos i hρ
  have hk := J.order
  have hm := i.mpos
  have hs₀ := A.shift_pos i H
  have hL := A.loss_pos i H
  intro W hW ε he
  let B := W+A.shiftCap i H
  have hB : 0 < B := add_pos hW hs₀
  let η := min ε (ε/2/A.loss i H)
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η*l ≤ ε :=
    (mul_le_of_le_one_right hη.le hl₁).trans (min_le_left _ _)
  have hη₂ : A.loss i H*η*l ≤ ε/2 :=
    (mul_le_of_le_one_right (mul_pos hL hη).le hl₁).trans
      (by rw [mul_comm,← le_div_iff₀ hL]; exact min_le_right _ _)
  have hγ := (small_gamma hk i).eventually
    (gt_mem_nhds (show 0 < ε/(i.m+1) by positivity))
  refine ⟨B,hB,?_⟩
  filter_upwards [small_pos,hγ,rounded i hk hρ hl,A.fees i hH (half_pos he),A.mesh i hH hB hη]
    with R hR hγ hn hf hmesh a ha ha₀ hw
  obtain ⟨n,d,hg,hn,hcount,hcost⟩ := hn
  have hd := hg.pos
  have hxy₀ : a.1+n*d = y*R := by rw [ha,hn]; unfold l; ring
  have hc : Cell (r*R) (n*d) a.1 := by
    refine ⟨by rw [hn]; positivity,?_,?_,?_⟩
    · rw [ha,abs_mul,abs_of_pos hR]; exact mul_le_mul_of_nonneg_right hx hR.le
    · rw [hxy₀,abs_mul,abs_of_pos hR]; exact mul_le_mul_of_nonneg_right hy hR.le
    · rw [hxy₀,ha]
      exact hs.imp (fun h => mul_nonpos_of_nonpos_of_nonneg h hR.le)
        (fun h => mul_nonneg h hR.le)
  have hmove : |a.2.2|+A.shiftCap i H*(n*d)*R^(2*k) ≤ B*R^(2*k+1) := by
    rw [hn]
    unfold B
    rw [pow_succ R (2*k)] at hw ⊢
    linarith only [hw,mul_le_of_le_one_left (show 0 ≤ A.shiftCap i H*R*R^(2*k)
      by positivity) hl₁]
  obtain ⟨b,w,hb,h⟩ := hmesh hg hr n a 0 hc hmove (Or.inl ha₀) (Or.inl rfl)
  obtain ⟨v,ht,hv⟩ := Trip.finish_count i w h.regular
  refine ⟨b,v,h.x.trans hxy₀,hb,?_,?_,?_,?_⟩
  · apply (abs_triangle _ a.2.2).trans
    linarith only [h.move,hmove]
  · rw [ht]
    apply h.time.trans
    rw [hn,show (y-x)/J.v 0 = 1/J.v 0*l by unfold l; ring]
    linarith only [mul_le_mul_of_nonneg_right hη₁ hR.le]
  · rw [h.pieces] at hv
    have ht₁ := (lt_div_iff₀ (show 0 < i.m+1 by positivity)).mp hγ
    change (v.len:ℝ)*R^(gamma k i) ≤ i.m*ρ*l+ε
    linarith only [mul_le_mul_of_nonneg_right hv (Real.rpow_pos_of_pos hR (gamma k i)).le,
      mul_le_mul_of_nonneg_left hcount hm.le,ht₁]
  · apply (h.estimate hl hR hn hcost (hf hg a b)).trans
    exact mul_le_mul_of_nonneg_right (by unfold l at *; linarith only [hη₂]) (pow_pos hR _).le

end Switching.Two
