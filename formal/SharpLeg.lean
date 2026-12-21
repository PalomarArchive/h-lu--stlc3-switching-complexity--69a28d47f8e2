module
public import MCSSStatementBase

public import SharpDual

@[expose] public section

/-! Long positive-speed legs are excluded by the coarse crossing estimate.
Every statement concerns the full (untrimmed) original leg. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}

open MeasureTheory

structure ShortLeg (J : Shape F k) (L : ℝ) {u : ℝ} {a b : State} (v : Leg F u a b) : Prop where
  pc : PC u
  tube : v.On (Regime J J.cap L)
  duration : v.h ≤ 2*L

def Leg.rad (_v : Leg F u a b) := max |a.1| |b.1|

namespace ShortLeg
variable {v : Leg F u a b}

theorem safe (h : ShortLeg J L v) : v.On (fun q => ‖q‖ ≤ J.r) :=
  h.tube.imp (fun _ h => h.safe)
theorem rad (h : ShortLeg J L v) : v.rad ≤ J.cap*L :=
  max_le h.tube.left.x h.tube.right.x
theorem all (h : ShortLeg J L v) : v.On (fun q => |q.1| ≤ v.rad) :=
  fun _ ht => J.ray_between h.pc h.safe ht
theorem sep (h : ShortLeg J L v) (hs : s ∈ Icc 0 v.h) (ht : t ∈ Icc 0 v.h) :
    |(v.g t).1-(v.g s).1| ≤ |t-s| := by
  rw [J.change_x h.pc h.safe hs ht,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr h.pc)
theorem diam (h : ShortLeg J L v) (hs : s ∈ Icc 0 v.h) (ht : t ∈ Icc 0 v.h) :
    |(v.g t).1-(v.g s).1| ≤ v.h :=
  (h.sep hs ht).trans (abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩)

theorem short_fast (J : Shape F k) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b},
      ShortLeg J L v → δ*L ≤ v.rad → 1/8 ≤ u → v.h ≤ η*L := by
  have hm := J.Mpos
  have hh := J.cap_pos
  have hk := J.order
  let P := 10^34*(2*J.cap+6*J.M*J.cap^(2*k))
  let D := δ^2*(η/8)^5
  have hd : 0 < D/2 := by unfold D; positivity
  filter_upwards [small_pos,small_mul J.cap one_pos,small_mul (2*J.M) one_pos,
    small_mul 2 one_pos,small_mul J.cap (show 0 < J.cap^(2*k) by positivity),
    small_pow P hd (by omega : 7 < 2*k+1)] with L hL h₁ h₂ h₃ h₄ h₅ u a b v h hr hu
  have hz : v.On (fun q => |q.2.2| ≤ (J.cap*L)^(2*k)) := h.tube.imp (fun _ hq => by
    apply hq.w.trans
    rw [mul_pow,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h₄.le (pow_pos hL (2*k)).le])
  have h₆ : J.M*v.h ≤ 1 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h.duration hm.le]
  have h₇ := J.increasing_gain .interval (s := v) h.pc h.safe h₁.le
    (h.tube.imp (fun _ h => h.x)) hz h₆ (h.duration.trans h₃.le) (by linarith)
  change v.rad^2*(b.1-a.1)^5 ≤ _ at h₇
  have h₈ : b.2.2-a.2.2 ≤ 2*J.cap*L^(2*k+1) := by
    linarith only [(le_abs_self _).trans h.tube.right.w,(neg_le_abs _).trans h.tube.left.w]
  have h₉ := mul_le_mul_of_nonneg_left h.duration
    (show 0 ≤ 3*(J.M*(J.cap*L)^(2*k)) by positivity)
  rw [mul_pow] at h₉ h₇
  have h₁₀ : v.rad^2*(b.1-a.1)^5 ≤ P*L^(2*k+1) := by
    unfold P
    rw [pow_succ L] at h₈ ⊢
    linarith only [h₇,h₈,h₉]
  by_contra! he
  have h₁₁ : η/8*L ≤ b.1-a.1 := by
    linarith only [J.ray_end h.pc h.safe,he,mul_le_mul_of_nonneg_right hu v.pos.le]
  have h₁₂ : (δ*L)^2*(η/8*L)^5 ≤ v.rad^2*(b.1-a.1)^5 := by gcongr
  have h₁₃ : 0 < D*L^7 := by unfold D; positivity
  rw [show (δ*L)^2*(η/8*L)^5 = D*L^7 by unfold D; ring] at h₁₂
  linarith only [h₁₀,h₁₂,h₁₃,h₅]

theorem uniform_lead (J : Shape F k) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u : ℝ} {a b : State} {v : Leg F u a b}, ShortLeg J L v →
      v.On (fun q => |(act F u q).2.1-lead J u*q.1| ≤ ε*L) := by
  have hh := J.cap_pos
  have hk := J.order
  filter_upwards [small_pos,small_lt one_pos,J.linear (show 0 < 2*J.cap by positivity) he]
    with L hL h₁ h u a b v hv
  exact hv.tube.imp fun q hq => h q hq.safe
    (hq.x.trans (by linarith only [mul_pos hh hL]))
    (by linarith only [hq.e,hq.w,mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hL.le h₁.le (by omega : 2 ≤ 2*k+1)) hh.le]) u hv.pc

end ShortLeg

namespace Leg
variable (v : Leg F u a b)
theorem anchor : ∃ t ∈ Icc 0 v.h, |(v.g t).1| = v.rad := by
  rcases le_total |a.1| |b.1| with h|h
  · exact ⟨v.h,right_mem_Icc.mpr v.pos.le,by rw [v.finish,rad,max_eq_right h]⟩
  · exact ⟨0,left_mem_Icc.mpr v.pos.le,by rw [v.start,rad,max_eq_left h]⟩

def part (hs : 0 ≤ s) (hh : 0 < h) (ht : s+h ≤ v.h) :
    Leg F u (v.g s) (v.g (s+h)) where
  h := h
  pos := hh
  g t := v.g (s+t)
  start := by simp
  finish := rfl
  cont := v.cont.comp' (by fun_prop) (fun t hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  ode := by
    intro t hx
    have h₁ := v.ode (s+t) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simpa only [Function.comp_def,one_smul] using h₁.scomp t ((hasDerivAt_id' t).const_add s)

theorem part_energy (hs : 0 ≤ s) (hh : 0 < h) (ht : s+h ≤ v.h) :
    (v.part hs hh ht).integral errSq ≤ v.integral errSq := by
  change (∫ t in (0:ℝ)..h, errSq (v.g (s+t))) ≤ _
  rw [intervalIntegral.integral_comp_add_left (fun t => errSq (v.g t)),add_zero]
  exact intervalIntegral.integral_mono_interval hs (by linarith) ht
    (Eventually.of_forall (fun t => sq_nonneg (v.g t).2.1)) (v.integrable cont_err)
end Leg

end Switching.Two
