module
public import MCSSStatementBase

public import TraceLeg

@[expose] public section

/-! Variation between any two points of a word's active-time trace. -/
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

theorem Along.trace (hf : Along F f φ) {w : Trip F C a b} (hc : ∀ {u}, C u → PC u)
    (h : w.On (fun q => ∀ u, C u → |φ u q| ≤ ν*wt u+ε+K*(wt u*errSq q)))
    (he : 0 ≤ ε) (hK : 0 ≤ K) (hs : w.Trace s q) (ht : w.Trace t q') :
    |f q-f q'| ≤ ν*|s-t|+ε*w.time+K*w.energy := by
  induction w generalizing s t q q' with
  | nil a =>
    rw [Trip.Trace] at hs ht
    simp [hs.1,hs.2,ht.1,ht.2,Trip.time,Trip.energy,Trip.active,Trip.total]
  | @cons a b c u hu v w ih =>
    rw [Trip.On] at h
    have h₀ : v.On (fun q => |φ u q| ≤ ν*wt u+ε+K*(wt u*errSq q)) := fun _ hₜ => h.1 _ hₜ _ hu
    have hW := (wt_mem (hc hu)).1
    have h₁ := mul_nonneg he v.pos.le
    have h₂ := mul_nonneg hK (mul_nonneg hW (v.integral_nonneg (f := errSq) fun _ _ => sq_nonneg _))
    have h₃ := mul_nonneg he w.nonneg
    have h₄ := mul_nonneg hK (w.en_nonneg hc)
    have hcross (x : ℝ) (hx : x ∈ Icc 0 v.h) (t : ℝ) (q : State)
        (ht : w.Trace (t-wt u*v.h) q) :
        |f (v.g x)-f q| ≤ ν*|wt u*x-t|+ε*(v.h+w.time)+K*(wt u*v.integral errSq+w.energy) := by
      have h₅ := hf.segment (hc hu) h₀ he hK hx.1 hx.2 le_rfl
      rw [v.finish,abs_sub_comm] at h₅
      have h₆ := ih h.2 w.initial ht
      have h₇ := (ht.mem hc).1
      rw [zero_sub,abs_neg,abs_of_nonneg h₇] at h₆
      have h₈ := mul_le_mul_of_nonneg_left hx.2 hW
      rw [abs_sub_comm (wt u*x),abs_of_nonneg (by linarith : 0 ≤ t-wt u*x)]
      linarith only [h₅,h₆,abs_sub_le (f (v.g x)) (f b) (f q)]
    rw [Trip.time,Trip.energy,Trip.active_cons,← Trip.energy]
    rw [Trip.Trace] at hs ht
    rcases hs with ⟨x,hx,rfl,rfl⟩|hx <;> rcases ht with ⟨y,hy,rfl,rfl⟩|hy
    · linarith only [hf.segment_abs (hc hu) h₀ he hK hy hx,h₃,h₄]
    · exact hcross x hx _ _ hy
    · rw [abs_sub_comm,abs_sub_comm s]
      exact hcross y hy _ _ hx
    · have h₅ := ih h.2 hx hy
      rw [sub_sub_sub_cancel_right] at h₅
      linarith only [h₁,h₂,h₅]

end Switching.Two
