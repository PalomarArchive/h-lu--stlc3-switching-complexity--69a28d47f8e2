module
public import MCSSStatementBase

public import SharpEnergy

@[expose] public section

/-! Every sufficiently short negative-axis word satisfies the same tube
and energy bounds, independently of the control alphabet and number of legs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def Shape.cap (J : Shape F k) := 256+32*J.M*2^(2*k)
theorem Shape.cap_big (J : Shape F k) : 256 ≤ J.cap :=
  le_add_of_nonneg_right (by have := J.Mpos; positivity)
theorem Shape.cap_pos (J : Shape F k) : 0 < J.cap := by linarith [J.cap_big]

structure Descent (J : Shape F k) (L : ℝ) {z : ℝ} (w : Trip F C 0 (0,0,z)) : Prop where
  pos : 0 < L
  neg : z < 0
  pc : ∀ {u}, C u → PC u
  time : w.time = 2*L
  tube : w.On (Regime J J.cap L)
  energy : w.energy ≤ J.cap*L^(2*k+1)
  small : J.M*w.time ≤ 1/2
  short : w.time ≤ 1

theorem Shape.descent (J : Shape F k) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} (w : Trip F C 0 (0,0,z)),
      (∀ {u}, C u → PC u) → z < 0 → w.time = 2*L → Descent J L w := by
  obtain ⟨U⟩ := room_exists J
  filter_upwards [small_pos,local_small J,small_mul (U.L*4) U.pos,
    small_mul 2 (by norm_num : (0:ℝ)<1)] with L hL hl hf h1 C z w hc hz ht
  have ha : U.Fits 0 (4*L) := by simpa [Room.Fits,mul_assoc] using hf
  have hw : w.time ≤ 4*L := by linarith
  have hM := J.Mpos
  have h₁ : J.M*w.time ≤ 1/2 := by
    linarith only [hl.control,mul_le_mul_of_nonneg_left hw hM.le]
  have hr := Room.rough hl w hc ha (by simpa using hL.le) (by simp; positivity)
    (by simp; positivity) hw
  have hs := hr.imp (Q := fun q => ‖q‖ ≤ J.r) (fun _ h => h.1)
  have hx : w.On (fun q => |q.1| ≤ 2*L) := (J.radius w hc hs).imp (fun _ h => by simpa [ht] using h)
  have hZ := J.negative_tube w hc hs hz.le h₁ hx
  have hZ' : w.On (fun q => |q.2.2| ≤ (2*L)^(2*k)) :=
    hZ.imp (fun _ h => h.trans (by linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2*L)^(2*k) by positivity)]))
  refine ⟨hL,hz,hc,ht,?_,?_,h₁,by linarith⟩
  · exact (hr.and hZ).imp fun q h => by
      refine ⟨h.1.1,h.1.2.1.trans (by gcongr; linarith [J.cap_big]),?_,h.2.trans ?_⟩
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
          (h.1.2.2.1.trans (mul_le_mul_of_nonneg_right J.cap_big (sq_nonneg _)))
      · rw [ht,mul_pow,pow_succ L]
        have hcap : 4*J.M*2^(2*k) ≤ J.cap := by
          unfold cap
          linarith only [show 0 ≤ J.M*2^(2*k) by positivity]
        linarith only [mul_le_mul_of_nonneg_right hcap (pow_pos hL (2*k+1)).le,
          mul_le_mul_of_nonneg_right hcap (show 0 ≤ L^(2*k)*L by positivity)]
  · have he := along_w.below w (ψ := fun u q => (1/8)*(wt u*errSq q)-2*J.M*(2*L)^(2*k))
      (fun _ => (continuous_const.mul (continuous_const.mul cont_err)).sub continuous_const)
      (((hs.and hx).and hZ').imp (fun q h u hu => by
        unfold errSq
        linarith only [J.uniform_floor q h.1.1 h.1.2 h.2 (hc hu)]))
    rw [w.total_sub (φ := fun u q => (1/8)*(wt u*errSq q))
      (ψ := fun _ _ => 2*J.M*(2*L)^(2*k))
      (fun _ => continuous_const.mul (continuous_const.mul cont_err))
      (fun _ => continuous_const),w.total_mul,w.total_const,ht] at he
    change 1/8*w.energy-2*L*(2*J.M*(2*L)^(2*k)) ≤ z-0 at he
    rw [mul_pow] at he
    rw [cap,pow_succ]
    linarith only [hz,he,show 0 ≤ L^(2*k)*L by positivity]

namespace Descent
variable {w : Trip F C 0 (0,0,z)}

theorem safe (h : Descent J L w) : w.On (fun q => ‖q‖ ≤ J.r) :=
  h.tube.imp (fun _ h => h.safe)

theorem active_const (h : Descent J L w) (r : ℝ) :
    w.active (fun _ => r) = L*r := by
  rw [w.active_const J h.pc h.safe,h.time]; simp

theorem mass_le (h : Descent J L w) (i : Kind) : w.mass i L ≤ L*J.cap^i.α := by
  rw [← h.active_const]
  apply w.active_mono h.pc (cont_low _ _) continuous_const
  exact h.tube.imp fun _ hq => Real.rpow_le_rpow (div_nonneg (abs_nonneg _) h.pos.le)
    ((div_le_iff₀ h.pos).mpr hq.x) i.αpos.le

theorem amplitude_le (h : Descent J L w) :
    w.amplitude k ≤ J.cap^(2*k)*L^(2*k+1) := by
  have ha := w.active_mono h.pc (cont_high k)
    (continuous_const (y := (J.cap*L)^(2*k))) (h.tube.imp (fun _ hq =>
      pow_le_pow_left₀ (abs_nonneg _) hq.x (2*k)))
  rwa [h.active_const,mul_pow,show L*(J.cap^(2*k)*L^(2*k)) =
    J.cap^(2*k)*L^(2*k+1) by rw [pow_succ]; ring] at ha
end Descent

theorem Jet.descent (A : Jet J) (hε : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → |z-(A.β*w.energy-A.d*w.amplitude k)| ≤ ε*L^(2*k+1) := by
  have hc := J.cap_pos
  let δ := ε/(J.cap+2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [A.expansion hc hδ] with L hl C z w hw
  have h := hl w hw.pc hw.tube
  change |z-0-(A.β*w.energy-A.d*w.amplitude k)| ≤ δ*(w.energy+w.time*L^(2*k)) at h
  rw [sub_zero,hw.time] at h
  apply h.trans
  have he : δ*(J.cap+2) = ε := div_mul_cancel₀ _ (by positivity)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (show w.energy ≤ J.cap*(L^(2*k)*L) by
    simpa [pow_succ] using hw.energy) hδ.le,congrArg (· * (L^(2*k)*L)) he]

end Switching.Two
