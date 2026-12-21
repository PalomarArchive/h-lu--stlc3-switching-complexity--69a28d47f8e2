module
public import MCSSStatementBase

public import AttainEnergy

@[expose] public section

/-! Compare the weighted high moment to a difference of potentials.
The estimate telescopes over all mesh cells, including the exceptional ones. -/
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


theorem close_moment (k : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R x y : ℝ}, 0 < R → |x| ≤ R → |y| ≤ 9*R →
      |x-y| ≤ δ*R → |x|^(2*k)-ε*R^(2*k) ≤ |y|^(2*k) := by
  let S := Icc (-9:ℝ) 9 ×ˢ Icc (-9:ℝ) 9
  let f := fun p : Plane => |p.1|^(2*k)-|p.2|^(2*k)
  let g := fun p : Plane => |p.1-p.2|
  have hz (p : Plane) (_ : p ∈ S) (h : g p ≤ 0) : f p ≤ 0 := by
    have h₁ : p.1 = p.2 := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    simp only [f,h₁,sub_self,le_refl]
  obtain ⟨δ,hδ,h⟩ := compact_slack (isCompact_Icc.prod isCompact_Icc)
    (by unfold f; fun_prop) (by unfold g; fun_prop) hz he
  refine ⟨δ,hδ,?_⟩
  intro R x y hR hx hy hxy
  have hm {x : ℝ} (h : |x| ≤ 9*R) : x/R ∈ Icc (-9:ℝ) 9 := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos hR,div_le_iff₀ hR]; exact h
  have h₁ := h (x/R,y/R) ⟨hm (by linarith),hm hy⟩ (by
    change |x/R-y/R| ≤ δ
    rw [← sub_div,abs_div,abs_of_pos hR,div_le_iff₀ hR]; exact hxy)
  simp only [f,abs_div,abs_of_pos hR,div_pow,← sub_div] at h₁
  linarith only [(div_le_iff₀ (pow_pos hR _)).mp h₁]

theorem Cell.potential (hc : Cell R d x) (k : ℕ) :
    ∃ y ∈ Icc x (x+d), Kind.antiHigh k (x+d)-Kind.antiHigh k x = |y|^(2*k)*d := by
  obtain ⟨y,hy,h⟩ := mvt (show x < x+d by linarith [hc.step])
    (f := Kind.antiHigh k) (d := fun z => z^(2*k)) (by unfold Kind.antiHigh; fun_prop)
    (fun t _ => Kind.dantiHigh k t)
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  rw [power_even,h,add_sub_cancel_left]

theorem Shot.amplitude (J : Shape F k) (i : Kind) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d δ z : ℝ} {a : State} {A : Jet J} (p : Shot A i H R d δ a z),
      Grid i k H R d → Cell R d a.1 → |activeFactor p.u-1/J.ν| ≤ ε →
      1/J.ν*(Kind.antiHigh k (a.1+d)-Kind.antiHigh k a.1)-9*ε*d*R^(2*k) ≤
        p.w.amplitude k := by
  obtain ⟨η,hη,hx⟩ := close_moment k he
  filter_upwards [small_pos,Grid.scaled i J.order H (show (0:ℝ)<9 by norm_num) hη]
    with R hR ht d δ z a A p hg hc hv
  have hd := hg.pos
  have hs := p.tube.imp (Q := fun q => ‖q‖ ≤ J.r) (fun _ h => h.safe)
  have h₁ := J.travel p.w i.pc hs
  have ht₀ := p.time.le.trans (p.speed.time hd).2
  obtain ⟨y,hy,hp⟩ := hc.potential k
  have hy₀ := (hc.inside hy).1.trans hc.radius
  have h₂ : p.p.On (fun q => |y|^(2*k)-ε*R^(2*k) ≤ highMoment k q) := by
    apply p.inheritOn
    apply (p.tube.and h₁).imp
    intro q h
    apply hx hR hy₀ (h.1.x.trans (mul_le_mul_of_nonneg_left hc.radius (by norm_num)))
    apply (abs_sub_le _ a.1 _).trans
    rw [abs_sub_comm a.1]
    linarith only [h.2,(hc.inside hy).2,ht₀,ht hg]
  have h₃ := mul_le_mul_of_nonneg_left (p.p.integral_ge (cont_high k) h₂) (wt_mem p.pc).1
  rw [← mul_assoc,p.mass] at h₃
  rw [hp,Trip.amplitude,p.active]
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (show 0 ≤ d*|y|^(2*k) by positivity)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right p.speed.factor
    (show 0 ≤ ε*d*R^(2*k) by positivity),mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hy₀ (2*k)) (mul_pos he hd).le]

end Switching.Two
