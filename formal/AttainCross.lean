module
public import MCSSStatementBase

public import AttainArms

@[expose] public section

/-! Reuse the coarse exact transverse crossing. On its sole negative
leg the affine x law and a refined midpoint estimate force the exit
abscissa to be -R+o(R). -/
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


theorem Trip.single_minus (w : Trip F End a b) (hn : w.len = 1)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hx : b.1 < a.1) :
    ∃ v : Leg F (-1) a b, v.h = w.time := by
  cases w with
  | nil => simp [len] at hn
  | cons hu p w =>
    cases w with
    | cons => simp [len] at hn
    | nil =>
      rw [On] at hs
      rcases hu with rfl|rfl
      · exact ⟨p,by simp [time]⟩
      · linarith only [J.ray_end right_pc hs.1,p.pos,hx]

theorem Room.cross (U : Room J) (hW : 0 < W) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in 𝓝[>] 0, ∀ a : State, a.1 = R → a.2.1 = 0 →
      |a.2.2| ≤ W*R^(2*k+1) →
      ∃ (b : State) (v : Leg F (-1) a b) (s : ℝ),
        0 < s ∧ |s-1| ≤ ε ∧ b.1 = -(s*R) ∧ b.2.1 = 0 ∧ v.h = (1+s)*R ∧
        |b.2.2| ≤ B*R^(2*k+1) ∧ b.2.2-a.2.2 ≤ ε*R^(2*k+1) := by
  have hJ := jumpCost_pos J.Mpos hW k
  let D := 4*J.M*(tailCost k+jumpCost J.M W k)
  let B := jumpCost J.M W k*16^(2*k+1)
  have hB : 0 < B := by unfold B; positivity
  have hk := J.order
  refine ⟨B,hB,?_⟩
  filter_upwards [small_pos,small_lt one_pos,small_mul (1+64*U.L) U.pos,
    small_pow (W*16^(2*k+1)) one_pos (by omega : 2 < 2*k+1),
    small_mul (D*16*16^(2*k+1)) he,small_uniform (local_small J) 16,
    small_uniform (J.linear (show (0:ℝ)<256 by norm_num) (show 0 < ε/32 by positivity)) 16]
    with R hR hr hfit hw hD hs hlin a hx hy hz
  have h₀ : W*(16*R)^(2*k+1) ≤ R^2 := by
    rw [mul_pow]; linarith only [hw]
  have h₁ : |a.2.2| ≤ W*(16*R)^(2*k+1) :=
    hz.trans (by gcongr; linarith)
  have h₂ := h₁.trans h₀
  have hf : U.Fits a (4*(16*R)) := by
    have hn : ‖a‖ ≤ R := box.mpr ⟨by rw [hx,abs_of_pos hR],by rw [hy,abs_zero]; exact hR.le,
      h₂.trans (by nlinarith)⟩
    unfold Fits; linarith only [hn,hfit]
  have hR' : 0 < 16*R := by positivity
  have hsc := hs _ hR' le_rfl
  have hp : R^2 ≤ (16*R)^2 := by nlinarith
  have he₀ : |a.2.1| ≤ (16*R)^2/1000000 := by rw [hy,abs_zero]; positivity
  obtain ⟨b,w,ht,hn,_,hb,hb',hw',hd⟩ := Room.jump .ends hsc hW hf (by rw [hx]; ring)
    he₀ h₁ (h₀.trans hp)
  obtain ⟨v,hv⟩ := w.single_minus hn (hf.local_data w end_pc ht) (by linarith)
  have hrough := Room.rough hsc (v.trip (C := End) (Or.inl rfl)) end_pc hf
    (by rw [hx,abs_of_pos hR]; linarith) (by rw [hy,abs_zero]; positivity)
    (h₂.trans hp) (by change v.h+0 ≤ _; rw [add_zero,hv]; exact ht)
  have hleg : v.On (fun q => ‖q‖ ≤ J.r ∧ |q.1| ≤ 5*(16*R) ∧
      |q.2.1|+|q.2.2| ≤ 256*(16*R)^2 ∧ FirstOrder J (16*R) q) := hrough.1
  have hsafe := hleg.imp (Q := fun q => ‖q‖ ≤ J.r) (fun _ h => h.1)
  have hlead := hleg.imp (fun q h => hlin _ hR' le_rfl q h.1
    (by linarith only [h.2.1,hR]) h.2.2.1 _ left_pc)
  have hmean := Leg.mean_linear left_pc hsafe hlead
  rw [hx,hy,hb',sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos v.pos] at hmean
  have hmid := le_of_mul_le_mul_right hmean v.pos
  have hL := (lead_bounds J).1
  rw [abs_mul,abs_of_pos (show 0 < lead J (-1) by linarith)] at hmid
  have hc := (le_mul_of_one_le_left (abs_nonneg _) hL).trans hmid
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hc
  refine ⟨b,v,-b.1/R,div_pos (neg_pos.mpr hb) hR,?_,?_,hb',?_,?_,?_⟩
  · rw [show -b.1/R-1 = -(R+b.1)/R by field_simp; ring,abs_div,abs_neg,abs_of_pos hR,
      div_le_iff₀ hR]
    linarith only [hc]
  · rw [div_mul_cancel₀ _ hR.ne',neg_neg]
  · have hx' := J.ray_end left_pc hsafe
    rw [add_mul,div_mul_cancel₀ _ hR.ne']
    linarith only [hx',hx]
  · unfold B; rw [mul_assoc,← mul_pow]; exact hw'
  · apply hd.trans
    change D*(16*R)*(16*R)^(2*k+1) ≤ _
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hD.le (pow_pos hR (2*k+1)).le]

end Switching.Two
