module
public import MCSSStatementBase

public import PaperIntegrating
public import PaperBlends

@[expose] public section

/-! A zero-error leg has exactly an intermediate active speed on
a one-sided arc. Use the integrating factor and Rolle's theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}

variable {E : ℝ → ℝ} {s : ℝ}

theorem Active.inside (p : Active g ψ X E h b) (hb : 0 < b) (hs : s ∈ Ioo 0 h) :
    X s ∈ Ioo (X 0) (X h) := by
  have ha : Ioo 0 s ⊆ Ioo 0 h := Ioo_subset_Ioo_right hs.2.le
  obtain ⟨t,_,ht⟩ := mvt hs.1 (p.xcont.mono (Icc_subset_Icc_right hs.2.le))
    (d := fun _ => b) (fun t ht => p.ray t (ha ht))
  obtain ⟨r,_,hr⟩ := mvt hs.2 (p.xcont.mono (Icc_subset_Icc_left hs.1.le))
    (d := fun _ => b) (fun t ht => p.ray t ⟨hs.1.trans ht.1,ht.2⟩)
  exact ⟨sub_pos.mp (ht.symm ▸ mul_pos hb (sub_pos.mpr hs.1)),
    sub_pos.mp (hr.symm ▸ mul_pos hb (sub_pos.mpr hs.2))⟩

theorem Active.rolle (p : Active g ψ X E h b) (hb : 0 < b)
    (hp : ∀ s ∈ Icc 0 h, Patch g ψ K (X s,E s))
    (hd : ∀ x ∈ Ioo (X 0) (X h), deriv ψ x ≠ 0)
    (h₀ : E 0 = 0) (hh : E h = 0) :
    ∃ x ∈ Ioo (X 0) (X h), b = velocity g ψ x := by
  have hc : ContinuousOn (weightedError g ψ X E) (Icc 0 h) :=
    (weight_cont p.pos (p.coeff_cont hp)).mul p.econt
  obtain ⟨s,hs,he⟩ := mvt (d := weightedRate g ψ X E b) p.pos hc
    (fun _ hs => p.integrating hp hs)
  rw [weightedError,weightedError,h₀,hh,mul_zero,mul_zero,sub_zero,sub_zero] at he
  have h₁ := p.inside hb hs
  have h₂ := (mul_eq_zero.mp he.symm).resolve_right p.pos.ne'
  have h₃ := mul_ne_zero (weight_pos (alongCoeff g ψ X E) s).ne' (hd _ h₁)
  exact ⟨X s,h₁,(sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left h₃)).symm⟩

theorem Straight.small (J : Shape F k) (P : ℝ) (hB : 0 < B) (hr : 0 < r) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {x y e₀ e₁} (S : Straight J P B L x y e₀ e₁),
      S.piece.On (fun q => ‖q‖ ≤ r) := by
  filter_upwards [small_pos,small_mul 9 hr,
    small_power (errConst B) hr (by decide : 0 < 3)] with L hL hx he x y e₀ e₁ S t ht
  have hu := S.trial.cell
  have hq := S.bounds t ht
  have hm := errConst_pos hB
  refine box.mpr ⟨hq.x.trans ((mul_le_mul_of_nonneg_left hu.radius
    (by norm_num : (0:ℝ) ≤ 9)).trans hx.le),hq.e.trans ?_,by simpa [piece,dropHeight,planeProj]
      using hr.le⟩
  apply le_trans _ he
  change errConst B*(extent x (y-x)*(y-x)^2) ≤ _
  rw [show L^3=L*L^2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu.radius
    (pow_le_pow_left₀ hu.step.le hu.width _) (by positivity) hL.le) hm.le

theorem Normal.zero_speed (N : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) (J : Shape (centered M ψ) k) (P : ℝ) (hB : 0 < B) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {x y} (S : Straight J P B L x y 0 0),
      ∃ t ∈ Ioo x y, activeSlope S.u = velocity g ψ t := by
  obtain ⟨r,hr,hh⟩ := (N.horizontal_legs D₀).2.active
  obtain ⟨K,r',_,hr',hp⟩ := N.patch D₀
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp D₀.local_speeds
  filter_upwards [Straight.small J P hB (lt_min hr hr'),small_lt hδ] with L hq hl x y S
  let v := S.piece
  have hw := S.speed.wp
  have ha := hh v hw (fun t ht => (hq S t ht).trans (min_le_left _ _))
  have h₀ : legX v 0 = x := by rw [legX,zero_div,v.start]
  have h₁ : legX v (wt S.u*v.h) = y := by rw [legX,mul_div_cancel_left₀ _ hw.ne',v.finish]
  have hm : ∀ s ∈ Icc 0 (wt S.u*v.h), Patch g ψ K (legX v s,legE v s) := by
    intro s hs
    have ht : s/wt S.u ∈ Icc 0 v.h :=
      ⟨div_nonneg hs.1 hw.le,(div_le_iff₀ hw).mpr (hs.2.trans_eq (mul_comm _ _))⟩
    have hu := box.mp ((hq S _ ht).trans (min_le_right _ _))
    exact hp _ (norm_prod_le_iff.mpr ⟨hu.1,hu.2.1⟩)
  have hv : ∀ t ∈ Ioo (legX v 0) (legX v (wt S.u*v.h)), deriv ψ t ≠ 0 := by
    rw [h₀,h₁]
    intro t ht
    have hcell := S.trial.cell
    have hc : x+(y-x) = y := add_sub_cancel _ _
    have ht' : |t| ≤ L := abs_le.mpr
      ⟨(abs_le.mp hcell.low).1.trans ht.1.le,ht.2.le.trans (abs_le.mp
        (show |y| ≤ L by rw [← hc]; exact hcell.high)).2⟩
    have ht₀ : t ≠ 0 := by
      rcases hcell.side with h|h
      · exact (ht.2.trans_le (hc ▸ h)).ne
      exact (h.trans_lt ht.1).ne'
    exact abs_pos.mp ((mul_pos D₀.signs.1 (abs_pos.mpr ht₀)).trans_le
      (hd (mem_closedBall_zero_iff.mpr (show ‖t‖ ≤ δ from ht'.trans hl.le))).2.2.2.1)
  have hb : 0 < activeSlope S.u := div_pos S.speed.pos hw
  have h₂ := ha.rolle hb hm hv (by rw [legE,zero_div,v.start])
    (by rw [legE,mul_div_cancel_left₀ _ hw.ne',v.finish])
  rwa [h₀,h₁] at h₂

end Switching.Two.Paper
