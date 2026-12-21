module
public import MCSSStatementBase

public import ActiveTrace

@[expose] public section

/-! The exact relation between normalized time and active time. All
trace statements include both endpoints of a zero-weight jump. -/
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


def activeSlope (u : ℝ) := u / wt u
def modeOfSlope (x : ℝ) := 2/(2-x)-1

theorem active_slope (hu : PC u) (hp : 0 < wt u) :
    activeSlope u = 2-1/wt u ∧ activeSlope u ≤ 1 := by
  have he : u = 2*wt u-1 := by unfold wt; ring
  refine ⟨?_,(div_le_iff₀ hp).mpr (by linarith only [hu.2,he])⟩
  rw [activeSlope,div_eq_iff hp.ne']
  field_simp
  linarith only [he]

theorem endpoint_slope (hu : End u) (hp : 0 < wt u) : activeSlope u = 1 := by
  rcases hu with rfl|rfl <;> norm_num [wt,activeSlope] at *

theorem slope_mode (hx : x ≤ 1) (hh : 0 < t) :
    PC (modeOfSlope x) ∧ wt (modeOfSlope x) = 1/(2-x) ∧
    0 < wt (modeOfSlope x) ∧ 0 < (2-x)*t ∧
    wt (modeOfSlope x)*((2-x)*t) = t ∧ activeSlope (modeOfSlope x) = x := by
  have h : 0 < 2-x := by linarith
  have h₁ : wt (modeOfSlope x) = 1/(2-x) := by unfold wt modeOfSlope; ring
  have h₂ : PC (modeOfSlope x) := by
    have h₃ : 2/(2-x) ≤ 2 := (div_le_iff₀ h).mpr (by linarith)
    unfold PC modeOfSlope
    constructor <;> linarith only [h₃,show 0 < 2/(2-x) by positivity]
  have h₃ : 0 < wt (modeOfSlope x) := by rw [h₁]; positivity
  refine ⟨h₂,h₁,h₃,mul_pos h hh,?_,?_⟩
  · rw [h₁]; field_simp
  rw [(active_slope h₂ h₃).1,h₁]
  field_simp
  ring

theorem Shape.active_ray (J : Shape F k) {p : Leg F u a b} (hu : PC u)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) (hp : 0 < wt u) (ht : t ∈ Icc 0 p.h) :
    (p.g t).1 = a.1 + activeSlope u*(wt u*t) := by
  rw [J.ray hu hs ht,activeSlope,← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem Shape.jump_ray (J : Shape F k) {p : Leg F u a b} (hu : PC u)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) (hp : wt u = 0) (ht : t ∈ Icc 0 p.h) :
    u = -1 ∧ (p.g t).1 = a.1-t ∧ wt u*t = 0 := by
  have he : u = -1 := by unfold wt at hp; linarith
  rw [J.ray hu hs ht,hp,he]
  exact ⟨rfl,by ring,zero_mul _⟩

namespace Trip
theorem clock_eq (J : Shape F k) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) :
    w.clock = (w.time+b.1-a.1)/2 := by rw [clock,w.active_const J hc hs,mul_one]

theorem Trace.horizontal (J : Shape F k) {w : Trip F C a b} {q : State} (hq : w.Trace s q)
    (hc : ∀ {u}, C u → PC u) (hs : w.On (fun q => ‖q‖ ≤ J.r)) :
    q.1-a.1 ≤ s ∧ b.1-q.1 ≤ w.clock-s := by
  induction w generalizing s with
  | nil a =>
    obtain ⟨rfl,rfl⟩ := hq
    simp [clock,active,total]
  | @cons a d b u hu p w ih =>
    rw [On] at hs
    have he : u ≤ wt u := by unfold wt; linarith only [(hc hu).2]
    have hx := J.ray_end (hc hu) hs.1
    rw [clock_cons]
    rcases hq with ⟨t,ht,rfl,rfl⟩|h
    · rw [J.ray (hc hu) hs.1 ht]
      have h₁ : b.1 - d.1 ≤ w.clock := along_x.above w (ψ := fun u _ => wt u*1)
        (fun _ => continuous_const) (hs.2.imp fun q h v hv => by
          rw [J.dx v (hc hv) q h,wt]
          linarith only [(hc hv).2])
      have h₃ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht.2)
      constructor
      · linarith only [mul_le_mul_of_nonneg_right he ht.1]
      linarith only [h₃,h₁,hx]
    obtain ⟨h₁,h₂⟩ := ih h hs.2
    exact ⟨by linarith only [h₁,hx,mul_le_mul_of_nonneg_right he p.pos.le],
      by linarith only [h₂]⟩
end Trip


namespace Trip
theorem trace_cover {P : State → Prop} {w : Trip F C a b}
    (h : ∀ {s q}, w.Trace s q → P q) : w.On P := by
  induction w with
  | nil => exact h (initial _)
  | cons hu p w ih =>
    exact ⟨fun _ ht => h (trace_leg hu p w ht),ih fun {_ _} hs => h (hs.prepend hu p)⟩

theorem half_clock (J : Shape F k) (w : Trip F C 0 b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hx : b.1 = 0) (ht : w.time = 2*L) :
    w.clock = L ∧ w.On (fun q => |q.1| ≤ L) := by
  have hh : w.clock = L := by rw [w.clock_eq J hc hs,hx,ht,Prod.fst_zero]; ring
  refine ⟨hh,trace_cover ?_⟩
  intro s q hq
  obtain ⟨h₁,h₂⟩ := hq.horizontal J hc hs
  obtain ⟨h₃,h₄⟩ := hq.mem hc
  rw [Prod.fst_zero] at h₁
  rw [hx] at h₂
  exact abs_le.mpr ⟨by linarith only [hh,h₂,h₃],by linarith only [hh,h₁,h₄]⟩

/-- For a horizontal return, the full-clock integral of an even
horizontal power is exactly twice its active-time integral. -/
theorem double_moment (J : Shape F k) (w : Trip F C 0 b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hx : b.1 = 0) (n : ℕ) :
    w.total (fun _ => highMoment n) = 2*w.amplitude n := by
  let φ := fun u q => 2*(wt u*highMoment n q)-highMoment n q
  have hh (u : ℝ) : Continuous (φ u) :=
    (continuous_const.mul (continuous_const.mul (cont_high n))).sub (cont_high n)
  have hn : 0 < 2*(n:ℝ)+1 := by positivity
  have he (q : State) (h : ‖q‖ ≤ J.r) (u : ℝ) (hu : C u) :
      (2*(n:ℝ)+1)*highMoment n q*(act F u q).1 = (2*(n:ℝ)+1)*φ u q := by
    rw [J.dx u (hc hu) _ h]
    unfold φ wt
    ring
  have h₁ := (along_power n).above w (ψ := fun u q => (2*(n:ℝ)+1)*φ u q)
    (fun u => continuous_const.mul (hh u)) (hs.imp fun q h u hu => (he q h u hu).le)
  have h₂ := (along_power n).below w (ψ := fun u q => (2*(n:ℝ)+1)*φ u q)
    (fun u => continuous_const.mul (hh u)) (hs.imp fun q h u hu => (he q h u hu).ge)
  have h₃ := le_antisymm h₂ h₁
  rw [hx,Prod.fst_zero,sub_self,total_mul] at h₃
  have h₄ := (mul_eq_zero.mp h₃).resolve_left hn.ne'
  unfold φ at h₄
  rw [w.total_sub (φ := fun u q => 2*(wt u*highMoment n q)) (ψ := fun _ => highMoment n)
    (fun _ => continuous_const.mul (continuous_const.mul (cont_high _))) (fun _ => cont_high _),
    w.total_mul,sub_eq_zero] at h₄
  exact h₄.symm
end Trip

end Switching.Two
