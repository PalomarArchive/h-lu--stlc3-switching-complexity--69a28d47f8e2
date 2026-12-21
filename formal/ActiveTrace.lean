module
public import MCSSStatementBase

public import SharpTest

@[expose] public section

/-! Active-time trace of a finite word. A zero-weight leg occupies one
active time, with both end values and every intermediate state retained. -/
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

namespace Trip
def clock (w : Trip F C a b) := w.active (fun _ => 1)

def Trace : {a b : State} → Trip F C a b → ℝ → State → Prop
  | a, _, .nil _, s, q => s = 0 ∧ q = a
  | _, _, .cons (u := u) _ v w, s, q =>
    (∃ t ∈ Icc 0 v.h, s = wt u*t ∧ q = v.g t) ∨ w.Trace (s-wt u*v.h) q

variable {w : Trip F C a b}
theorem clock_cons (hu : C u) (v : Leg F u a b) (w : Trip F C b c) :
    (cons hu v w).clock = wt u*v.h+w.clock := by
  rw [clock,active_cons,Leg.integral_const,mul_one]; rfl

theorem clock_nonneg (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) : 0 ≤ w.clock :=
  w.active_nonneg hc (w.everywhere fun _ => zero_le_one)

theorem initial (w : Trip F C a b) : w.Trace 0 a := by
  cases w with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ v _ => exact Or.inl ⟨0,⟨le_rfl,v.pos.le⟩,(mul_zero _).symm,v.start.symm⟩

theorem terminal (w : Trip F C a b) : w.Trace w.clock b := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons hu v w ih =>
    rw [Trace,clock_cons]
    exact Or.inr (by rw [add_sub_cancel_left]; exact ih)

theorem Trace.mem (hs : w.Trace s q) (hc : ∀ {u}, C u → PC u) : s ∈ Icc 0 w.clock := by
  induction w generalizing s with
  | nil => exact ⟨hs.1.symm.le,hs.1.le⟩
  | @cons a b c u hu v w ih =>
    have h₀ := (wt_mem (hc hu)).1
    rw [clock_cons]
    rcases hs with ⟨t,ht,rfl,rfl⟩|h
    · exact ⟨mul_nonneg h₀ ht.1,(mul_le_mul_of_nonneg_left ht.2 h₀).trans
        (le_add_of_nonneg_right (w.clock_nonneg hc))⟩
    obtain ⟨h₁,h₂⟩ := ih h
    exact ⟨by linarith only [h₁,mul_nonneg h₀ v.pos.le],by linarith only [h₂]⟩

theorem Trace.on (hs : w.Trace s q) (h : w.On P) : P q := by
  induction w generalizing s with
  | nil => exact hs.2.symm ▸ h
  | cons _ v w ih =>
    rw [On] at h
    rcases hs with ⟨t,ht,_,rfl⟩|h'
    · exact h.1 t ht
    · exact ih h' h.2

theorem Trace.prepend (hu : C u) (v : Leg F u c a) (h : w.Trace s q) :
    (cons hu v w).Trace (wt u*v.h+s) q := by
  rw [Trace]; right; rwa [add_sub_cancel_left]

theorem trace_leg (hu : C u) (v : Leg F u a b) (w : Trip F C b c)
    (ht : t ∈ Icc 0 v.h) : (cons hu v w).Trace (wt u*t) (v.g t) := Or.inl ⟨t,ht,rfl,rfl⟩

end Trip

theorem Descent.clock {w : Trip F C 0 (0,0,z)} (hw : Descent J L w) : w.clock = L := by
  rw [Trip.clock,hw.active_const,mul_one]

end Switching.Two
