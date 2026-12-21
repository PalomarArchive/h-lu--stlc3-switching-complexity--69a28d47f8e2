module
public import MCSSStatementBase

public import AttainVertical

@[expose] public section

/-! Additive accounting for a constant-density mesh. The potential
difference is included in the increment. An interior node incurs no
boundary charge, counted once from each adjacent cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


namespace Jet
variable (A : Jet J)
def inc (a b : State) := b.2.2-a.2.2+A.d/J.ν*(Kind.antiHigh k b.1-Kind.antiHigh k a.1)
def penalty (i : Kind) (d : ℝ) (q : State) : ℝ :=
  if q.2.1 = A.mark i q.1 d then 0 else 1
def unitCost (i : Kind) (H R d r η : ℝ) :=
  A.initialCost i*(r*R)^2*d^i.power+A.loss i H*η*R^(2*k)
def fee (i : Kind) (H R d : ℝ) := A.border i H*d*R^(2*k)

theorem inc_add (a b c : State) : A.inc a b+A.inc b c = A.inc a c := by
  unfold inc; ring
theorem penalty_mem (i : Kind) (d : ℝ) (a : State) : A.penalty i d a ∈ Icc (0:ℝ) 1 := by
  unfold penalty; split <;> norm_num
theorem fee_nonneg (i : Kind) (H R : ℝ) (hd : 0 < d) : 0 ≤ A.fee i H R d := by
  have := A.boundary_pos i
  unfold fee border
  exact mul_nonneg (by positivity) ((even_two_mul k).pow_nonneg _)
end Jet

theorem Shot.bill (p : Shot A i H R d δ a z) (hg : Grid i k H R d)
    (hc : Cell R d a.1) (hx : |a.1| ≤ r*R) (he : 0 < η) (hδ : δ ≤ η)
    (hv : |(activeFactor p.u)^i.j-(1/J.ν)^i.j| ≤ η) :
    A.β*p.w.energy ≤ A.initialCost i*(r*R)^2*d^i.power*d+
      A.modelError i*H^2*η*d*R^(2*k)+
      A.fee i H R d*(A.penalty i d a+A.penalty i d p.b) := by
  have hi := A.initial_pos i
  have hm := A.error_pos i
  have hd := hg.pos
  have hf := A.fee_nonneg i H R hd
  have hq := mul_nonneg hf (add_nonneg (A.penalty_mem i d a).1 (A.penalty_mem i d p.b).1)
  by_cases h : a.2.1 = A.mark i a.1 d ∧ z = A.mark i (a.1+d) d
  · have h₁ := p.sharp hc he hδ h.1 h.2 hv
    have h₂ := mul_le_mul_of_nonneg_left (hg.weight J.order) (mul_pos hm he).le
    have h₃ : a.1^2 ≤ (r*R)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_pos hi (pow_pos hd i.j)).le
    rw [Kind.j,pow_succ d i.power] at h₁ h₂ h₄
    linarith only [h₁,h₂,h₄,hq]
  · have h₁ : 1 ≤ A.penalty i d a+A.penalty i d p.b := by
      rw [Jet.penalty,Jet.penalty,p.x,p.e]
      split_ifs <;> norm_num
      tauto
    have h₂ : A.β*p.w.energy ≤ A.fee i H R d := by
      rw [Jet.fee,Jet.border]
      linarith only [p.coarse hc,mul_le_mul_of_nonneg_left (hg.weight J.order)
        (A.boundary_pos i).le]
    have hR := hc.positive.trans_le hc.radius
    exact h₂.trans ((le_mul_of_one_le_right hf h₁).trans
      (le_add_of_nonneg_left (by positivity)))

structure Mesh (A : Jet J) (i : Kind) (H R d r η : ℝ) (n : ℕ)
    {a b : State} (w : Trip F i.allows a b) : Prop where
  x : b.1 = a.1+n*d
  pieces : w.pieces i = n
  regular : w.On (Regular F)
  time : w.time ≤ (1/J.v 0+η)*(n*d)
  move : |b.2.2-a.2.2| ≤ A.shiftCap i H*(n*d)*R^(2*k)
  cost : A.inc a b ≤ A.unitCost i H R d r η*(n*d)+A.fee i H R d*(A.penalty i d a+A.penalty i d b)

theorem Trip.append_pieces (w : Trip F C a b) (v : Trip F C b c) (i : Kind) :
    (w.append v).pieces i = w.pieces i+v.pieces i := by
  cases i <;> simp [pieces]

theorem Mesh.append {n m : ℕ} {w : Trip F i.allows a b} {v : Trip F i.allows b c}
    (h : Mesh A i H R d r η n w) (h' : Mesh A i H R d r η m v)
    (hb : b.2.1 = A.mark i b.1 d) : Mesh A i H R d r η (n+m) (w.append v) := by
  have hp : A.penalty i d b = 0 := ite_eq_left hb
  refine ⟨by rw [h'.x,h.x,Nat.cast_add]; ring,
    by rw [Trip.append_pieces,h.pieces,h'.pieces],
    (w.append_on v _).mpr ⟨h.regular,h'.regular⟩,?_,?_,?_⟩
  · rw [Trip.append_time,Nat.cast_add]
    linarith only [h.time,h'.time]
  · rw [Nat.cast_add]
    apply (abs_sub_le _ b.2.2 _).trans
    linarith only [h.move,h'.move]
  · have h₀ := h.cost
    have h₁ := h'.cost
    rw [hp] at h₀ h₁
    rw [Nat.cast_add,← A.inc_add a b c]
    linarith only [h₀,h₁]

end Switching.Two
