module
public import MCSSStatementBase

public import MeanWindow

@[expose] public section

/-! Two pure pulses for one cell. The internal empty trip occurs
only at a zero weight. The duration identity is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

theorem Window.pulse (H : Window V r M K S) (i : Bool)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (h : a+t ≤ S) (hp : ‖p‖ ≤ M*a) :
    ∃ y, ∃ w : Trip V p y, w.time = t ∧ ‖y‖ ≤ M*(a+t) ∧ ‖y-p‖ ≤ M*t ∧
      ∀ q, ‖q‖ ≤ r → ‖y-p-t • V i q‖ ≤ K*(‖p-q‖+M*t)*t := by
  have hm := H.speed.le
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨p,.nil _,rfl,by simpa using hp,by simp,by simp⟩
  have hpr := (hp.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right ht.le).trans h)
    hm)).trans H.room.le
  obtain ⟨y,l,hl⟩ := H.arc i p hpr t ht ((le_add_of_nonneg_left ha).trans h)
  have hb : ‖p‖ + M*l.h < r := by
    rw [hl]
    apply (add_le_add_left hp _).trans_lt
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left h hm).trans_lt H.room
  have hs (u) (hu : u ∈ Icc 0 l.h) : ‖l.g u‖ ≤ r :=
    (l.stays hm (H.norm i) hb u hu).trans hb.le
  have hd (u) (hu : u ∈ Icc 0 l.h) : ‖l.g u-p‖ ≤ M*t := by
    have h' := l.move hu (M := M)
      fun v hv => H.norm i _ (hs _ (Icc_subset_Icc_right hu.2 hv))
    exact h'.trans (mul_le_mul_of_nonneg_left (hu.2.trans_eq hl) hm)
  have hy := hd _ (right_mem_Icc.mpr l.pos.le)
  rw [l.finish] at hy
  refine ⟨y,single l,(single_time _).trans hl,?_,hy,?_⟩
  · linarith only [hp,hy,norm_le_norm_sub_add y p]
  intro q hq
  have he (u) (hu : u ∈ Icc 0 l.h) : ‖V i (l.g u)-V i q‖ ≤ K*(‖p-q‖+M*t) := by
    apply (H.lip _ _ _ (hs _ hu) hq).trans
    apply mul_le_mul_of_nonneg_left _ H.coeff.le
    have hh := norm_add_le (l.g u-p) (p-q)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh,hd _ hu]
  have hh := sub_linear _ l.pos.le l.ode he
  rwa [l.finish,l.start,sub_zero,hl] at hh

omit [NormedSpace ℝ E] in
lemma err_two {a b c d e : E} {A B : ℝ} (h : ‖b-a-d‖ ≤ A) (h' : ‖c-b-e‖ ≤ B) :
    ‖c-a-(d+e)‖ ≤ A+B := by
  rw [show c-a-(d+e) = (b-a-d)+(c-b-e) by abel]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem Window.pulses (H : Window V r M K S) (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : s+t ≤ δ) (h : a+(s+t) ≤ S) (hp : ‖p‖ ≤ M*a)
    (hq : ‖q‖ ≤ r) (he : ‖p-q‖ ≤ M*δ) :
    ∃ y, ∃ w : Trip V p y, w.time = s+t ∧ ‖y‖ ≤ M*(a+(s+t)) ∧
      ‖y-p-(s • V false q+t • V true q)‖ ≤ 2*K*M*δ*(s+t) := by
  obtain ⟨z,u,hu,hz,hu',h₁⟩ := H.pulse false ha hs (by linarith) hp
  obtain ⟨y,v,hv,hy,_,h₂⟩ := H.pulse true (add_nonneg ha hs) ht (by linarith) hz
  obtain ⟨w,_,hw⟩ := u.append v
  rw [add_assoc] at hy
  refine ⟨y,w,by rw [hw,hu,hv],hy,?_⟩
  have hm := H.speed.le
  have hk := H.coeff.le
  have hx : K*(‖p-q‖+M*s) ≤ 2*K*M*δ := by
    rw [show 2*K*M*δ = K*(M*δ+M*δ) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add he
      (mul_le_mul_of_nonneg_left (by linarith only [ht,hl]) hm)) hk
  have hzq : ‖z-q‖ ≤ M*s+M*δ := by
    have hh := norm_add_le (z-p) (p-q)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans (add_le_add hu' he)
  have hz' : K*(‖z-q‖+M*t) ≤ 2*K*M*δ := by
    rw [show 2*K*M*δ = K*(M*δ+M*δ) by ring]
    apply mul_le_mul_of_nonneg_left _ hk
    linarith only [hzq,mul_le_mul_of_nonneg_left hl hm]
  rw [mul_add]
  exact err_two ((h₁ q hq).trans (mul_le_mul_of_nonneg_right hx hs))
    ((h₂ q hq).trans (mul_le_mul_of_nonneg_right hz' ht))

end Switching.Relax
