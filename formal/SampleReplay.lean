module
public import MCSSStatementBase

public import SampleArcs

@[expose] public section

/-! Realization and lossless merging of consecutive minus arcs in a
sample prefix. Both replay and total time use the input list order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

open Two Two.Affine Physical
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}

def time : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (a,b)::w => a+b+time w

def replay : List (ℝ × ℝ) → Col → Col
  | [],v => v
  | (a,b)::w,v => replay w (exp (a • minus+b • plus) *ᵥ v)

theorem Legal.realize (D : Coding W fields i.allows) (g : Legal i w) (hv : v 0 = 1) :
    (replay w v) 0 = 1 ∧ ∃ l, Physical.Path W l (state v) (state (replay w v)) ∧
    l.length = w.length ∧ Physical.duration l = time w := by
  induction w generalizing v with
  | nil => exact ⟨hv,[],rfl,rfl,rfl⟩
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨_,_,hp,hu⟩ := g _ (List.mem_cons_self ..)
    obtain ⟨h₀,j,hj⟩ := arc D hv hp hu
    obtain ⟨h₁,l,h₂,h₃,h₄⟩ := ih (fun _ h => g _ (List.mem_cons_of_mem _ h)) h₀
    exact ⟨h₁,(j,a+b)::l,⟨_,hj,h₂⟩,by simp [h₃],by simp [Physical.duration,time,h₄]⟩

theorem merge (a b : ℝ) (w : List (ℝ × ℝ)) (v : Col) :
    replay ((a,0)::(b,0)::w) v = replay ((a+b,0)::w) v := by
  simp only [replay,zero_smul,add_zero,mulVec_mulVec]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl minus).smul_left b).smul_right a),
    ← add_smul,add_comm b a]

def push (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a,b)]
  | (c,d)::w => if b = 0 ∧ d = 0 then (a+c,0)::w else (a,b)::(c,d)::w

def net : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (a,b)::w => push a b (net w)

theorem pushed (a b : ℝ) (w : List (ℝ × ℝ)) :
    (push a b w).length ≤ w.length+1 ∧
    time (push a b w) = a+b+time w ∧
    ∀ v, replay (push a b w) v = replay ((a,b)::w) v := by
  cases w with
  | nil => exact ⟨le_rfl,rfl,fun _ => rfl⟩
  | cons e w =>
    obtain ⟨c,d⟩ := e
    rw [push]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by simp,by simp [time,add_assoc],fun _ => (merge _ _ _ _).symm⟩
    · exact ⟨le_rfl,rfl,fun _ => rfl⟩

theorem Legal.push_valid (g : Legal i w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) (hu : i.allows (control a b)) :
    Legal i (push a b w) := by
  have had : Legal i ((a,b)::w) := by
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact ⟨ha,hb,hp,hu⟩
    · exact g _ h
  cases w with
  | nil => exact had
  | cons e w =>
    obtain ⟨c,d⟩ := e
    rw [push]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨hc,_,_,_⟩ := g _ (List.mem_cons_self ..)
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · refine ⟨add_nonneg ha hc,le_rfl,?_,?_⟩
        · change 0 < a+c+0
          simpa using add_pos_of_pos_of_nonneg hp hc
        · simpa [control] using i.left
      · exact g _ (List.mem_cons_of_mem _ he)
    · exact had

theorem Legal.reduced (g : Legal i w) :
    Legal i (net w) ∧ (net w).length ≤ w.length ∧ time (net w) = time w ∧
    ∀ v, replay (net w) v = replay w v := by
  induction w with
  | nil => exact ⟨g,le_rfl,rfl,fun _ => rfl⟩
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,hp,hu⟩ := g _ (List.mem_cons_self ..)
    obtain ⟨hg,hl,ht,hr⟩ := ih (fun _ h => g _ (List.mem_cons_of_mem _ h))
    obtain ⟨h₁,h₂,h₃⟩ := pushed a b (net w)
    rw [net]
    refine ⟨hg.push_valid ha hb hp hu,h₁.trans (Nat.succ_le_succ hl),?_,?_⟩
    · rw [h₂,ht,time]
    · intro v
      rw [h₃,replay,replay,hr]

end Switching.Certificate.Sample
