module
public import MCSSStatementBase

public import AttainSpeed

@[expose] public section

/-! Uniform horizontal error along all trials, before shooting. -/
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


namespace TrialBound
theorem node_tube (hb : TrialBound J i H B D R d a b) (hc : Cell R d a.1)
    (h₀ : R^(2*k) ≤ d^(i.degree+1)) :
    |b.2.1|+|b.2.2| ≤ (driftCap B D+2)*spread i a.1 d := by
  have hr : R^(2*k) ≤ spread i a.1 d := h₀.trans (by
    rw [pow_succ,spread,mul_comm]
    exact mul_le_mul_of_nonneg_right hc.span (pow_pos hc.step _).le)
  linarith only [hb.e,hb.w,hr]

theorem residual (J : Shape F k) (i : Kind) (H : ℝ) (hB : 0 < B) (hD : 0 < D)
    (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ} {a b : State} {u : ℝ}, Trial i k H B R d a →
      TrialBound J i H B D R d a b → PC u →
      |(act F u b).2.1-J.forcing u b.1| ≤ ε*extent a.1 d*d^(i.degree-1) := by
  have hm := J.Mpos
  have hd := drift_pos hB hD
  filter_upwards [Grid.node i J.order H one_pos,small_mul (J.M*(driftCap B D+2)) he]
    with R h₁ h₂ d a b u ha hb hu
  have h := hb.node_tube ha.cell (by simpa using h₁ ha.grid)
  apply (J.horiz _ hu _ hb.safe).trans
  apply (mul_le_mul_of_nonneg_left h hm.le).trans
  have h₃ := (mul_le_mul_of_nonneg_left ha.cell.width
    (show 0 ≤ J.M*(driftCap B D+2) by positivity)).trans h₂.le
  unfold spread
  have hh := ha.grid.pos
  have hr := ha.cell.positive
  conv_lhs => rw [show i.degree = i.degree-1+1 by have := i.degree_pos; omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ extent a.1 d*d^(i.degree-1) by positivity)]

theorem first (J : Shape F k) (H : ℝ) (hB : 0 < B) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d : ℝ} {a b : State} {u : ℝ}, Trial .ends k H B R d a →
      TrialBound J .ends H B D R d a b → PC u →
      |(act F u b).2.1-lead J u*b.1| ≤ ε*extent a.1 d := by
  have hd := drift_pos hB hD
  let K := 9+(driftCap B D+2)
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [Grid.node .ends J.order H one_pos,small_uniform (J.linear hk he) 1]
    with R h₁ h₂ d a b u ha hb hu
  have ht := hb.node_tube ha.cell (by simpa using h₁ ha.grid)
  have hr := ha.cell.positive
  apply h₂ _ hr (by rw [one_mul]; exact ha.cell.radius) b hb.safe _ _ u hu
  · exact hb.x.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) hr.le)
  · apply ht.trans
    have h : spread .ends a.1 d ≤ (extent a.1 d)^2 := by
      rw [spread,Kind.degree,pow_one,sq]
      exact mul_le_mul_of_nonneg_left ha.cell.span hr.le
    apply mul_le_mul (by unfold K; linarith) h (ha.cell.spread_pos _).le hk.le
end TrialBound

theorem Leg.mean_linear {v : Leg F u a b} (hu : PC u) (hs : v.On (fun q => ‖q‖ ≤ J.r))
    {D : ℝ} (hb : v.On (fun q => |(act F u q).2.1-D*q.1| ≤ ε)) :
    |b.2.1-a.2.1-D*((a.1+b.1)/2)*v.h| ≤ ε*v.h := by
  let f := fun t => (v.g t).2.1-D*(a.1*t+u*t^2/2)
  let g := fun t => (act F u (v.g t)).2.1-D*(v.g t).1
  have hc : ContinuousOn f (Icc 0 v.h) := by have := v.cont; unfold f; fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 v.h) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    convert (v.dy _ ht).fun_sub (((h.const_mul a.1).fun_add
      (((h.fun_pow 2).const_mul u).div_const 2)).const_mul D) using 1
    unfold g
    rw [J.ray hu hs (Ioo_subset_Icc_self ht)]
    norm_num only; ring
  have h := mvtAbs v.pos.le hc hd (fun t ht => hb _ (Ioo_subset_Icc_self ht))
  unfold f at h
  rw [v.finish,v.start,sub_zero] at h
  rw [J.ray_end hu hs]
  convert h using 2
  ring

theorem Leg.mean_sign {v : Leg F u a b} (hu : PC u) (hs : v.On (fun q => ‖q‖ ≤ J.r))
    {σ D : ℝ} (hb : v.On (fun q => D*q.1-ε ≤ σ*(act F u q).2.1)) :
    (D*((a.1+b.1)/2)-ε)*v.h ≤ σ*(b.2.1-a.2.1) := by
  let f := fun t => σ*(v.g t).2.1-D*(a.1*t+u*t^2/2)
  let g := fun t => σ*(act F u (v.g t)).2.1-D*(v.g t).1
  have hc : ContinuousOn f (Icc 0 v.h) := by have := v.cont; unfold f; fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 v.h) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    convert ((v.dy _ ht).const_mul σ).fun_sub (((h.const_mul a.1).fun_add
      (((h.fun_pow 2).const_mul u).div_const 2)).const_mul D) using 1
    unfold g
    rw [J.ray hu hs (Ioo_subset_Icc_self ht)]
    norm_num only; ring
  have h := mvtLower v.pos.le hc hd (L := -ε)
    (fun _ ht => by unfold g; linarith only [hb _ (Ioo_subset_Icc_self ht)])
  unfold f at h
  rw [v.finish,v.start,sub_zero] at h
  rw [J.ray_end hu hs]
  linarith only [h]

end Switching.Two
