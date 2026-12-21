module
public import MCSSStatementBase

public import DyadicExponential
public import SampleReplay

@[expose] public section

/-! A tick stores two nonnegative multiples of 2^(-448) and the
Taylor order minus one. The kernel checks the admissibility and
duration of every entry and the output enclosure of a whole block. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Switching.Certificate.Dyadic
open Set Filter Metric
open scoped Topology

open Matrix NormedSpace Two.Affine.Flow
open scoped Matrix.Norms.Operator NNReal
variable {A : Mat} {p q : Col} {i j k n : ℕ} {a b h x y : ℝ}
variable {A₀ B₀ F₀ : Box}
variable {u v : Vec}
open Sample Two
abbrev Tick := ℕ × ℕ × ℕ
abbrev Data := List Tick
variable {d f m : ℕ} {l l' : Data} {w : Vec} {i₀ : Kind}

def ticks (n : ℕ) := n*2^704

def admissible (i : Kind) (a b : ℕ) : Bool :=
  decide (0 < a+b ∧ 88*(a+b) ≤ scale) &&
    match i with
    | .ends => decide (a = 0 ∨ b = 0)
    | .interval => true

def check (i : Kind) (l : Data) : Bool :=
  l.all fun e => admissible i (ticks e.1) (ticks e.2.1)

noncomputable def decode (l : Data) : List (ℝ × ℝ) :=
  l.map fun e => (val (ticks e.1),val (ticks e.2.1))

def elapsed : Data → ℕ
  | [] => 0
  | (a,b,_)::l => ticks a+ticks b+elapsed l

def update (u : Vec) (e : Tick) :=
  advance (.fixed (ticks e.1)) (.fixed (ticks e.2.1)) .one u e.2.2

def run (l : Data) (u : Vec) := l.foldl update u

theorem real_time (l : Data) : time (decode l) = val (elapsed l) := by
  induction l with
  | nil => exact val_zero.symm
  | cons e l ih =>
    obtain ⟨a,b,n⟩ := e
    simp only [decode,List.map_cons,time,elapsed,val_add] at ih ⊢
    rw [ih]

theorem val_small (g : 88*(i+j) ≤ scale) : 88*(val i + val j) ≤ 1 := by
  have h := val_mono g
  rw [mul_comm (88:ℕ),val_mul,val_add,val_scale] at h
  push_cast at h
  rw [mul_comm]
  exact h

theorem validated (g : admissible i₀ i j = true) :
    i₀.allows (control (val i) (val j)) ∧ 0 < val i+val j ∧
      88*(|val i|+|val j|) ≤ 1 := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have hp := val_pos h₁
  rw [val_add] at hp
  rw [abs_of_nonneg (val_nonneg _),abs_of_nonneg (val_nonneg _)]
  refine ⟨?_,hp,val_small h₂⟩
  cases i₀ with
  | ends =>
    change decide (i = 0 ∨ j = 0) = true at k
    rcases of_decide_eq_true k with rfl|rfl
    · right
      rw [val_zero,zero_add] at hp
      rw [Sample.control,val_zero,zero_add,div_self hp.ne']
      norm_num
    · left
      rw [Sample.control,val_zero,zero_div,mul_zero,zero_sub]
  | interval =>
    exact (convex_segment Affine.fields (p := val j/(val i+val j))
      ⟨div_nonneg (val_nonneg _) hp.le,
        (div_le_one hp).mpr (le_add_of_nonneg_left (val_nonneg _))⟩).1

theorem check_cons (a b n : ℕ) (l : Data) (i : Kind) :
    check i ((a,b,n)::l) = true ↔ admissible i (ticks a) (ticks b) = true ∧
    check i l = true := by simp only [check,List.all_cons,Bool.and_eq_true_iff]

theorem check_ok (g : check i₀ l = true) : Legal i₀ (decode l) := by
  induction l with
  | nil => simp [Legal,decode]
  | cons e l ih =>
    obtain ⟨a,b,n⟩ := e
    obtain ⟨h₁,h₂⟩ := (check_cons ..).mp g
    obtain ⟨h₃,h₄,_⟩ := validated h₁
    intro e he
    rw [decode,List.map_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨val_nonneg _,val_nonneg _,h₄,h₃⟩
    · exact ih h₂ _ he



theorem repr₀ (p : Col) : replay (decode []) p = p := rfl
theorem run₀ (u : Vec) : run [] u = u := List.foldl_nil

theorem repr₁ (a b n : ℕ) (l : Data) (p : Col) :
    replay (decode ((a,b,n)::l)) p =
    replay (decode l) (exp (coeff (val (ticks a)) (val (ticks b))) *ᵥ p) := rfl

theorem run₁ (a b n : ℕ) (l : Data) (u : Vec) :
    run ((a,b,n)::l) u = run l (advance (.fixed (ticks a)) (.fixed (ticks b)) .one u n) := by
  unfold run
  rw [List.foldl_cons]
  rfl

theorem run_ok (g : check i₀ l = true) (hp : p 0 = 1) (hu : u.Has p) :
    replay (decode l) p 0 = 1 ∧ (run l u).Has (replay (decode l) p) := by
  induction l generalizing p u with
  | nil => rw [repr₀,run₀]; exact ⟨hp,hu⟩
  | cons e l ih =>
    obtain ⟨a,b,n⟩ := e
    obtain ⟨h₁,h₂⟩ := (check_cons ..).mp g
    have h₃ := advance_ok (Box.has_fixed (ticks a)) (Box.has_fixed (ticks b))
      (show Box.one.Has (p 0) by rw [hp]; exact Box.has_one) hu (validated h₁).2.2 n
    have H := ih (p := exp (coeff (val (ticks a)) (val (ticks b))) *ᵥ p)
      (u := advance (.fixed (ticks a)) (.fixed (ticks b)) .one u n)
      h₂ ((invariant (val (ticks a)) (val (ticks b)) p).trans hp) h₃
    rw [repr₁,run₁]
    exact H

end Switching.Certificate.Dyadic
