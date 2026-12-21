module
public import MCSSStatementBase

public import PaperDiscardArc

@[expose] public section

/-! Hölder on a list of whole pieces. Zero-weight pieces contribute
neither to the sum nor to the count. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection


abbrev Score (G : Pair) := ∀ {u : ℝ} {a b : State}, Leg G u a b → ℝ

def total (f : Score G) : {a b : State} → Trip G α₀ a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons _ v w => f v+total f w

structure Word (J : Shape G k) (D r L : ℝ) (w : Trip G α₀ a₀ b₀) : Prop where
  input : ∀ {u}, α₀ u → PC u
  time : w.time ≤ 2*L
  tube : w.On (fun p => ‖p‖ ≤ r)
  x : w.On (fun p => |p.1| ≤ L)
  paid : w.energy ≤ D*L^(2*k+1)

namespace Word
variable {p : State} {hu : α₀ u} {v : Leg G u a₀ p} {w' : Trip G α₀ p b₀}

theorem split (W : Word J₀ D r L (.cons hu v w')) :
    Short J₀ D r L v ∧ Word J₀ D r L w' := by
  obtain ⟨hc,ht,ht',hx,he⟩ := W
  rw [Trip.time] at ht
  rw [Trip.On] at ht' hx
  rw [Trip.energy,Trip.active_cons,← Trip.energy] at he
  change energy v+w'.energy ≤ _ at he
  have h₁ : 0 ≤ energy v := mul_nonneg (wt_mem (hc hu)).1 v.en_nonneg
  exact ⟨⟨hc hu,(le_add_of_nonneg_right w'.nonneg).trans ht,ht'.1,hx.1,
      (le_add_of_nonneg_right (w'.en_nonneg hc)).trans he⟩,
    hc,(le_add_of_nonneg_left v.pos.le).trans ht,ht'.2,hx.2,(le_add_of_nonneg_left h₁).trans he⟩

variable {w : Trip G α₀ a₀ b₀} {f : Score G}

/-- The power cost is the only estimate needed of an individual piece. -/
structure Charge (J : Shape G k) (α₀ : Alphabet) (D r L P : ℝ) (i : Kind)
    (f : Score G) : Prop where
  eligible : ∀ {a b u} {v : Leg G u a b}, α₀ u → Short J D r L v →
    0 ≤ f v ∧ (wt u = 0 → f v = 0) ∧ P*(f v)^i.j ≤ energy v

theorem tangent (W : Word J₀ D r L w) (hP : 0 ≤ P) (hf : Charge J₀ α₀ D r L P i f)
    (ht : 0 ≤ t) :
    0 ≤ total f w ∧ (w.liveCount = 0 → total f w = 0) ∧
      P*((i.j:ℝ)*t^i.power*total f w-(i.power:ℝ)*t^i.j*(w.liveCount:ℝ)) ≤ w.energy := by
  induction w with
  | nil a => simp [total,Trip.liveCount,Trip.energy,Trip.active,Trip.total]
  | @cons a b c u hu v w ih =>
    obtain ⟨V,W'⟩ := W.split
    obtain ⟨h₁,h₂,h₃⟩ := ih W'
    obtain ⟨h₄,h₅,h₆⟩ := hf.eligible hu V
    have hz (h : liveCharge u = 0) : f v = 0 := by
      apply h₅
      by_contra! hh
      have : 0 < wt u := lt_of_le_of_ne (wt_mem V.input).1 hh.symm
      exact zero_ne_one (h.symm.trans ((charge_iff V.input).mpr this))
    rw [Trip.liveCount,total,Nat.cast_add]
    refine ⟨add_nonneg h₄ h₁,?_,?_⟩
    · intro h
      rw [h₂ (by omega),hz (by omega),zero_add]
    have h₇ : (i.j:ℝ)*t^i.power*f v-(i.power:ℝ)*t^i.j*(liveCharge u:ℝ) ≤ (f v)^i.j := by
      rcases (show liveCharge u = 0 ∨ liveCharge u = 1 by unfold liveCharge; split <;> simp)
        with h|h
      · rw [h,hz h,Nat.cast_zero,mul_zero,mul_zero,sub_zero]
        exact pow_nonneg (by norm_num) _
      rw [h,Nat.cast_one,mul_one,sub_le_iff_le_add]
      exact i.tangent h₄ ht
    have h₈ := (mul_le_mul_of_nonneg_left h₇ hP).trans h₆
    rw [Trip.energy,Trip.active_cons,← Trip.energy]
    change _ ≤ energy v+w.energy
    linarith only [h₃,h₈]

theorem holder (W : Word J₀ D r L w) (hP : 0 ≤ P) (hf : Charge J₀ α₀ D r L P i f) :
    0 ≤ total f w ∧ P*(total f w)^i.j ≤ (w.liveCount:ℝ)^i.power*w.energy := by
  obtain ⟨h₁,h₂,_⟩ := W.tangent hP hf (le_refl 0)
  refine ⟨h₁,?_⟩
  rcases Nat.eq_zero_or_pos w.liveCount with h|h
  · rw [h₂ h,zero_pow (show i.j ≠ 0 by unfold Kind.j; omega),mul_zero]
    exact mul_nonneg (by positivity) (w.en_nonneg W.input)
  let t := total f w/w.liveCount
  have hn : 0 < (w.liveCount:ℝ) := by exact_mod_cast h
  have ht : 0 ≤ t := div_nonneg h₁ hn.le
  have he : total f w = t*w.liveCount := (div_mul_cancel₀ _ hn.ne').symm
  have hx := (W.tangent hP hf ht).2.2
  rw [he,show (i.j:ℝ) = (i.power:ℝ)+1 by simp [Kind.j],Kind.j,pow_succ] at hx
  rw [he,mul_pow,Kind.j,pow_succ t,pow_succ (w.liveCount:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hx (pow_pos hn i.power).le]

end Word

end Selection

end Switching.Two.Paper
