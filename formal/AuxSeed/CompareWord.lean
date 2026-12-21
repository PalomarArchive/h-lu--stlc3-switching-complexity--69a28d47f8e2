module

public import AuxSeed.CompareShape

@[expose] public section

/-! A synchronized pair of genuine words carries all knot times and
controls, not only the total time. A relation is imposed throughout
every closed leg, including those of zero active weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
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

namespace Trip
inductive Paired {F G : Pair} {C : Alphabet} (P : State → State → Prop) :
    {a b a' b' : State} → Trip F C a b → Trip G C a' b' → Prop where
  | nil {a a' : State} (ha : P a a') : Paired P (.nil a) (.nil a')
  | cons {a b c a' b' c' : State} {u : ℝ} {hu : C u}
      {s : Leg F u a b} {s' : Leg G u a' b'} {w : Trip F C b c} {w' : Trip G C b' c'}
      (ht : s.h = s'.h) (hs : ∀ t ∈ Icc 0 s.h, P (s.g t) (s'.g t))
      (hw : Paired P w w') : Paired P (.cons hu s w) (.cons hu s' w')

variable {P Q : State → State → Prop} {w : Trip F C a b} {w' : Trip G C a' b'}

namespace Paired
theorem counts (h : Paired P w w') :
    w.time = w'.time ∧ w.len = w'.len ∧ w.liveCount = w'.liveCount := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons ht _ _ ih => simp [time,len,liveCount,ht,ih.1,ih.2.1,ih.2.2]

theorem last (h : Paired P w w') : P b b' := by
  induction h with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

theorem imp (h : Paired P w w') (hf : ∀ q q', P q q' → Q q q') : Paired Q w w' := by
  induction h with
  | nil h => exact .nil (hf _ _ h)
  | cons ht hs _ ih => exact .cons ht (fun _ ht => hf _ _ (hs _ ht)) ih

theorem transfer (h : Paired P w w') {f g : State → Prop} (hf : ∀ q q', P q q' → (f q ↔ g q')) :
    w.On f ↔ w'.On g := by
  induction h with
  | nil h => exact hf _ _ h
  | @cons a b c a' b' c' u hu s s' w w' ht hs _ ih =>
    rw [On,On,ih]
    apply and_congr_left'
    unfold Leg.On
    rw [← ht]
    exact forall_congr' fun t => forall_congr' fun hh => hf _ _ (hs t hh)

theorem peak (h : Paired (fun q q' => q.1 = q'.1) w w') :
    w.Peak r ↔ w'.Peak r := by
  have hx (t : ℝ) : w.On (fun q => |q.1| ≤ t) ↔ w'.On (fun q => |q.1| ≤ t) :=
    h.transfer fun _ _ he => by rw [he]
  simp only [Peak,hx]
end Paired

theorem match_word {J' : Shape G k} {V : Room J'} (w : Trip F C a b)
    (hc : ∀ {u}, C u → PC u) (hs : w.On (fun q => ‖q‖ ≤ J.r))
    (ha : a.1 = a'.1) (hf : V.Fits a' w.time) :
    ∃ b', ∃ w' : Trip G C a' b', Paired (fun q q' => q.1 = q'.1) w w' := by
  induction w generalizing a' with
  | nil => exact ⟨_,_,.nil ha⟩
  | @cons a b c u hu s w ih =>
    rw [On] at hs
    rw [time] at hf
    have hh := hc hu
    have ht : s.h ≤ s.h+w.time := le_add_of_nonneg_right w.nonneg
    have hb := hf.after hh s.pos w.nonneg le_rfl
    have he : b.1 = (V.run u a' s.h).1 := by
      rw [J.ray_end hh hs.1,ha,hf.end_x hh s.pos ht]
    obtain ⟨c',w',hw'⟩ := ih hs.2 he hb
    refine ⟨c',.cons hu (hf.leg hh s.pos ht) w',.cons rfl ?_ hw'⟩
    intro t h
    rw [J.ray hh hs.1 h,ha,J'.ray hh (hf.leg_data hh s.pos ht) h]

end Trip

end ProofSeedSwitching.Two
