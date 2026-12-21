module
public import MCSSStatementBase

public import TraceSequence

@[expose] public section

/-! Compare an active integral with a primitive in active time.
The bounds apply even to a zero-weight leg, where the primitive is
constant throughout the physical integration interval. -/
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

variable {G₀ : ℝ → ℝ}
namespace Leg
theorem primitive (v : Leg F u a b) (hu : PC u)
    (hd : ∀ t, HasDerivAt G₀ (g t) t) (hf : Continuous f)
    (h : ∀ t ∈ Icc 0 v.h, |f (v.g t)-g (l+wt u*t)| ≤ ε+K*errSq (v.g t)) :
    |wt u*v.integral f-(G₀ (l+wt u*v.h)-G₀ l)| ≤
      ε*(wt u*v.h)+K*(wt u*v.integral errSq) := by
  let P := fun t => G₀ (l+wt u*t)
  have hP (t : ℝ) : HasDerivAt P (wt u*g (l+wt u*t)) t := by
    convert (hd _).comp t (((hasDerivAt_id' t).const_mul (wt u)).const_add l) using 1
    · rfl
    ring
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  let r := fun q => ε+K*errSq q
  have hr : Continuous r := continuous_const.add (continuous_const.mul cont_err)
  have hb (t : ℝ) (ht : t ∈ Ioo 0 v.h) : wt u*(f (v.g t)-r (v.g t)) ≤ wt u*g (l+wt u*t) ∧
      wt u*g (l+wt u*t) ≤ wt u*(f (v.g t)+r (v.g t)) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h t (Ioo_subset_Icc_self ht))
    unfold r
    constructor <;> apply mul_le_mul_of_nonneg_left _ (wt_mem hu).1 <;> linarith only [h₁,h₂]
  have h₁ : v.integral (fun q => wt u*(f q-r q)) ≤ P v.h-P 0 :=
    integrate_below v.pos.le hc.continuousOn (d := fun t => wt u*g (l+wt u*t))
      (fun t _ => hP t) (g := fun t => wt u*(f (v.g t)-r (v.g t)))
      (continuousOn_const.mul ((hf.sub hr).comp_continuousOn v.cont)) (fun _ ht => (hb _ ht).1)
  have h₂ : P v.h-P 0 ≤ v.integral (fun q => wt u*(f q+r q)) :=
    integrate_above v.pos.le hc.continuousOn (d := fun t => wt u*g (l+wt u*t))
      (fun t _ => hP t) (g := fun t => wt u*(f (v.g t)+r (v.g t)))
      (continuousOn_const.mul ((hf.add hr).comp_continuousOn v.cont)) (fun _ ht => (hb _ ht).2)
  have h₃ : v.integral r = v.h*ε+K*v.integral errSq := by
    unfold r
    rw [v.integral_add continuous_const (show Continuous (fun q => K*errSq q)
      from continuous_const.mul cont_err),v.integral_const,v.integral_mul]
  rw [v.integral_mul,v.integral_sub hf hr,h₃] at h₁
  rw [v.integral_mul,v.integral_add hf hr,h₃] at h₂
  simp only [P,mul_zero,add_zero] at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]
end Leg

theorem Trip.primitive (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hd : ∀ t, HasDerivAt G₀ (g t) t) (hf : Continuous f)
    (h : ∀ {s q}, w.Trace s q → |f q-g (l+s)| ≤ ε+K*errSq q) :
    |w.active f-(G₀ (l+w.clock)-G₀ l)| ≤ ε*w.clock+K*w.energy := by
  induction w generalizing l with
  | nil => simp [clock,energy,active,total]
  | @cons a b c u hu v w ih =>
    have h₁ := v.primitive (hc hu) hd hf (fun t ht => h (Trip.trace_leg hu v w ht))
    have h₂ := ih (l := l+wt u*v.h) (fun hs => by
      rw [add_assoc]; exact h (hs.prepend hu v))
    rw [active_cons,clock_cons,energy,active_cons,← energy,← add_assoc l]
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
    apply abs_le.mpr
    constructor <;> linarith only [h₃,h₄,h₅,h₆]

end Switching.Two
