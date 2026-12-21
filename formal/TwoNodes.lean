module
public import MCSSStatementBase

public import TwoLegBound

@[expose] public section

/-! Telescoping an inequality at the break points of a finite word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

namespace Trip

def Nodes : {a b : State} → Trip F C a b → (State → Prop) → Prop
  | _, _, .nil a, P => P a
  | a, _, .cons _ _ w, P => P a ∧ w.Nodes P

theorem Nodes.left {w : Trip F C a b} {P : State → Prop} (h : w.Nodes P) : P a := by
  cases w with
  | nil => exact h
  | cons => rw [Nodes] at h; exact h.1

theorem Nodes.imp {w : Trip F C a b} {P Q : State → Prop} (h : w.Nodes P)
    (he : ∀ a, P a → Q a) : w.Nodes Q := by
  induction w with
  | nil => exact he _ h
  | cons _ _ _ ih =>
    rw [Nodes] at h ⊢
    exact ⟨he _ h.1,ih h.2⟩

theorem On.nodes {w : Trip F C a b} {P : State → Prop} (h : w.On P) : w.Nodes P := by
  induction w with
  | nil => exact h
  | cons _ _ _ ih =>
    rw [On] at h
    rw [Nodes]
    exact ⟨h.1.left,ih h.2⟩

theorem peak (w : Trip F C a b) (f : State → ℝ) :
    ∃ q : State, w.Nodes (fun y => f y ≤ f q) ∧ ∀ P : State → Prop, w.Nodes P → P q := by
  induction w with
  | nil a => exact ⟨a,le_rfl,fun _ h => h⟩
  | @cons a b c u h s w ih =>
    obtain ⟨q,hq,he⟩ := ih
    rcases le_total (f a) (f q) with h|h
    · refine ⟨q,?_,?_⟩
      · rw [Nodes]; exact ⟨h,hq⟩
      · intro P hp; rw [Nodes] at hp; exact he _ hp.2
    · exact ⟨a,by rw [Nodes]; exact ⟨le_rfl,hq.imp (fun _ hx => hx.trans h)⟩,fun _ hp => hp.left⟩

theorem telescope {t : ℝ} (f : State → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {P : State → Prop}
    (leg : ∀ {a b : State} {u : ℝ} (s : Leg F u a b), C u → s.On P →
      s.h ≤ 1 → s.h ≤ t → f b-f a ≤ A*s.h+B)
    (w : Trip F C a b) (hw : w.On P) (ht : w.time ≤ 1) (ht0 : w.time ≤ t) :
    f b-f a ≤ A*w.time+B*w.len ∧
    w.Nodes (fun q => f b-(A*w.time+B*w.len) ≤ f q ∧ f q ≤ f a+(A*w.time+B*w.len)) := by
  induction w with
  | nil => simp [time,len,Nodes]
  | @cons a c b u hu s w ih =>
    rw [On] at hw
    rw [time] at ht ht0
    have hl := leg s hu hw.1 (by linarith [w.nonneg]) (by linarith [w.nonneg])
    obtain ⟨h1,h2⟩ := ih hw.2 (by linarith [s.pos]) (by linarith [s.pos])
    rw [time,len,Nat.cast_add,Nat.cast_one,Nodes]
    have hm := mul_nonneg ha s.pos.le
    refine ⟨by linarith,⟨by linarith,by
      have hw0 := w.nonneg
      have hs0 := s.pos
      exact le_add_of_nonneg_right (by positivity)⟩,?_⟩
    exact h2.imp fun q h => ⟨by linarith only [h.1,hm,hb],by linarith only [h.2,hl]⟩

end Trip

variable {k : ℕ}

namespace Shape
variable (J : Shape F k)

theorem peak_bound (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) {r : ℝ} (hx : w.Nodes (fun q => |q.1| ≤ r)) :
    w.On (fun q => |q.1| ≤ r) := by
  induction w with
  | nil => exact hx
  | cons hu s w ih =>
    rw [Trip.Nodes] at hx
    rw [Trip.On] at hs ⊢
    exact ⟨fun _ ht => (J.ray_between (hc hu) hs.1 ht).trans (max_le hx.1 hx.2.left),ih hs.2 hx.2⟩

theorem peak_cost_witness (i : Kind) {z : ℝ} (w : Trip F i.allows 0 (0,0,z))
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hz : z < 0)
    (ht : J.M*w.time ≤ 1/2) (ht' : w.time ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ w.time ∧ (∀ B, w.On (fun q => |q.1| ≤ B) → r ≤ B) ∧ ∀ d : ℝ, 0 ≤ d →
      d^i.power*r^3 ≤ 15*10^34*J.M*w.time*r^(2*k) + 3*r^2*d^(i.power+1)*w.len := by
  obtain ⟨q,hq,he⟩ := w.peak (fun a => |a.1|)
  let r := |q.1|
  have hr : r ≤ w.time := by simpa [r] using he _ (J.radius w i.pc hs).nodes
  have hh := J.peak_bound w i.pc hs hq
  have hw := J.negative_tube w i.pc hs hz.le ht hh
  have hrp : 0 < r := by
    have hr0 : 0 ≤ r := abs_nonneg _
    by_contra! h
    have heq : r = 0 := le_antisymm h hr0
    have h0 : 2*k ≠ 0 := by have := J.order; omega
    have hd : |z| ≤ 2*J.M*w.time*r^(2*k) := hw.right
    rw [heq,zero_pow h0,mul_zero,abs_of_neg hz] at hd
    linarith
  refine ⟨r,hrp,hr,fun _ h => he _ h.nodes,?_⟩
  intro d hd
  let P : State → Prop := fun y => (‖y‖ ≤ J.r ∧ |y.1| ≤ r) ∧ |y.2.2| ≤ r^(2*k)
  let f : State → ℝ := fun y => d^i.power * y.1^3 - 3*10^34*y.2.2
  let A := 9*10^34*J.M*r^(2*k)
  let B := 3*r^2*d^(i.power+1)
  have hM := J.Mpos
  have hp : w.On P := (hs.and hh).and (hw.imp fun _ h =>
    h.trans (by linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hrp.le (2*k))]))
  have hleg {a b : State} {u : ℝ} (s : Leg F u a b) (hu : i.allows u)
      (h : s.On P) (h1 : s.h ≤ 1) (h2 : J.M*s.h ≤ 1) : f b-f a ≤ A*s.h+B := by
    have h3 := J.leg_support i hu (s := s) (fun t ht => (h t ht).1.1) (hr.trans ht')
      (fun t ht => (h t ht).1.2) (fun t ht => (h t ht).2) h2 h1 hd
    unfold f A B
    linarith only [h3]
  have htel := (Trip.telescope (t := w.time) f (A := A) (B := B) (P := P)
    (by unfold A; positivity) (by unfold B; positivity) (fun s h h' h1 h2 => hleg s h h' h1
      (by linarith [mul_le_mul_of_nonneg_left h2 hM.le])) w hp ht' le_rfl).2
  have hqz : |q.2.2| ≤ 2*J.M*w.time*r^(2*k) := he _ hw.nodes
  obtain ⟨hl,hu⟩ := he _ htel
  change d^i.power*0^3-3*10^34*z-(A*w.time+B*w.len) ≤ d^i.power*q.1^3-3*10^34*q.2.2 at hl
  change d^i.power*q.1^3-3*10^34*q.2.2 ≤ d^i.power*0^3-3*10^34*0+(A*w.time+B*w.len) at hu
  unfold A B at hl hu
  obtain ⟨h1,h2⟩ := abs_le.mp hqz
  have heq : d^i.power*r^3 = |d^i.power*q.1^3| := by rw [abs_mul,abs_pow,abs_pow,abs_of_nonneg hd]
  rw [heq,abs_le]
  constructor <;> linarith only [hl,hu,h1,h2,hz]

theorem peak_cost (i : Kind) {z : ℝ} (w : Trip F i.allows 0 (0,0,z))
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (hz : z < 0)
    (ht : J.M*w.time ≤ 1/2) (ht' : w.time ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ w.time ∧ ∀ d : ℝ, 0 ≤ d →
      d^i.power*r^3 ≤ 15*10^34*J.M*w.time*r^(2*k) + 3*r^2*d^(i.power+1)*w.len := by
  obtain ⟨r,hr,htm,_,h⟩ := J.peak_cost_witness i w hs hz ht ht'
  exact ⟨r,hr,htm,h⟩

end Shape

end Switching.Two
