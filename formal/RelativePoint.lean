module
public import MCSSStatementBase

public import RelativeIntegral

@[expose] public section

/-! Uniform pointwise error and size estimates inside a short horizontal
return, with a height bound W which will later be the true maximum. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

variable {K : ℝ}

theorem predicted_le (hβ : 0 < β) (hd : 0 < d) (hu : PC u) :
    |predicted k β d u a| ≤ (β+d)*rawCost k u a := by
  obtain ⟨h₁,h₂⟩ := wt_mem hu
  have hx : 0 ≤ highMoment k a := by unfold highMoment; positivity
  have hy : 0 ≤ errSq a := sq_nonneg _
  have hz := tail4_nonneg k a
  rw [predicted,abs_mul,abs_of_nonneg h₁,rawCost]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) h₁).trans
  rw [abs_of_nonneg (mul_nonneg hβ.le hy),abs_of_nonneg (mul_nonneg hd.le hx)]
  linarith only [mul_le_of_le_one_left (mul_nonneg hd.le hx) h₂,
    mul_nonneg hβ.le (add_nonneg hx hz),mul_nonneg hd.le (add_nonneg (mul_nonneg h₁ hy) hz)]

namespace Room
variable (U : Room J)

def errRate (K : ℝ) := K*(4*U.L)
theorem errRate_pos (hK : 1 ≤ K) : 0 < U.errRate K :=
  mul_pos (zero_lt_one.trans_le hK) (mul_pos (by norm_num) U.Lpos)

theorem short_ball (w : Trip F C 0 b) (hc : ∀ {u}, C u → PC u) (ht : w.time = 2*L)
    (hL : 0 < L) (hs : 4*U.L*L ≤ U.d) : w.On (fun q => ‖q‖ ≤ 4*U.L*L) := by
  have h : ‖(0:State)‖+U.L*w.time < 4*U.L*L := by
    rw [norm_zero,ht]; linarith only [mul_pos U.Lpos hL]
  exact (w.stays U.Lpos.le (fun u hu q hq => U.bounded u (hc hu) q (hq.trans hs)) h).imp
    fun _ hq => hq.le

theorem pointwise (hβ : 0 < β) (hd : 0 < d) (h : Relative F k β d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {b : State}
      (w : Trip F C 0 b), (∀ {u}, C u → PC u) → w.time = 2*L →
      ∀ W : ℝ, w.On (fun q => |q.2.2| ≤ W) →
      w.On (fun q => ∀ u, C u →
        |(act F u q).2.2-predicted k β d u q| ≤ M*L*rawCost k u q+U.L*W ∧
        |(act F u q).2.2| ≤ M*rawCost k u q+U.L*W) := by
  obtain ⟨K,hK,hK'⟩ := h
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hK'
  have hM := U.errRate_pos hK
  refine ⟨U.errRate K+(β+d),by positivity,?_⟩
  filter_upwards [small_pos,small_lt one_pos,small_mul (4*U.L) hr,small_mul (4*U.L) U.pos]
    with L hL hl h₁ h₂ C b w hc ht W hW
  refine ((U.short_ball w hc ht hL h₂.le).and hW).imp ?_
  intro q hq u hu
  have hs := hq.1.trans h₂.le
  have hp : ‖(q.1,q.2.1)‖ ≤ 4*U.L*L := by
    rw [norm_prod_le_iff]
    exact ⟨(box.mp hq.1).1,(box.mp hq.1).2.1⟩
  have hn := raw_nonneg k (hc hu) q
  have hb := hr' (mem_closedBall_zero_iff.mpr (hp.trans h₁.le)) u (hc hu)
  have hq' : ‖q-planeProj q‖ ≤ |q.2.2| := by simp [planeProj,norm_prod_le_iff]
  have hz : |(act F u q).2.2-(act F u (planeProj q)).2.2| ≤ U.L*W :=
    (box.mp (U.lip u (hc hu) q _ hs (planeProj_bound hs))).2.2.trans
      (mul_le_mul_of_nonneg_left (hq'.trans hq.2) U.Lpos.le)
  have hh : |(act F u q).2.2-predicted k β d u q| ≤ U.errRate K*L*rawCost k u q+U.L*W := by
    apply (abs_sub_le _ (act F u (planeProj q)).2.2 _).trans
    rw [add_comm _ (U.L*W)]
    refine add_le_add hz (hb.trans ?_)
    rw [errRate,mul_assoc K _ L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hK)) hn
  constructor
  · exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (add_pos hβ hd).le) hL.le) hn) le_rfl)
  have h₃ := abs_sub_le (act F u q).2.2 (predicted k β d u q) 0
  rw [sub_zero,sub_zero] at h₃
  linarith only [h₃,hh,predicted_le (a := q) (k := k) hβ hd (hc hu),
    mul_le_mul_of_nonneg_left hl.le (mul_nonneg hM.le hn)]
end Room

end Switching.Two
