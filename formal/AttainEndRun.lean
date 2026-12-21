module
public import MCSSStatementBase

public import AttainResidual

@[expose] public section

/-! A symmetric cell consists of three genuine positive-duration legs.
Its middle leg is the only one seen by the active integral. -/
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


def symmetric (U : Room J) (a : State) (d u : ℝ) :=
  U.run (-1) (U.run 1 (U.run (-1) a (backTime u d)) (live u d)) (backTime u d)

structure EndArcs (F : Pair) (a b : State) (d u : ℝ) where
  c : State
  q : State
  first : Leg F (-1) a c
  up : Leg F 1 c q
  last : Leg F (-1) q b
  hf : first.h = backTime u d
  hu : up.h = live u d
  hl : last.h = backTime u d

namespace Room.Fits

theorem parts (hf : U.Fits a (8*d)) (hd : 0 < d) (hu : Speed u) :
    U.Fits a (backTime u d) ∧
    U.Fits (U.run (-1) a (backTime u d)) (live u d+backTime u d) ∧
    U.Fits (U.run 1 (U.run (-1) a (backTime u d)) (live u d)) (backTime u d) := by
  have hb := hu.retreat hd
  have hl := hu.live_pos hd
  have ht := hu.total d
  have hm := (hu.time hd).2
  have hi := hf.after left_pc hb (add_pos hl hb).le (by linarith)
  exact ⟨hf.mono (by linarith),hi,hi.after right_pc hl hb.le le_rfl⟩

def arcs (hf : U.Fits a (8*d)) (hd : 0 < d) (hu : Speed u) :
    EndArcs F a (symmetric U a d u) d u where
  c := U.run (-1) a (backTime u d)
  q := U.run 1 (U.run (-1) a (backTime u d)) (live u d)
  first := (hf.parts hd hu).1.leg left_pc (hu.retreat hd) le_rfl
  up := (hf.parts hd hu).2.1.leg right_pc (hu.live_pos hd)
    (le_add_of_nonneg_right (hu.retreat hd).le)
  last := (hf.parts hd hu).2.2.leg left_pc (hu.retreat hd) le_rfl
  hf := rfl
  hu := rfl
  hl := rfl

theorem continuous_sym (hf : U.Fits a (8*d)) (hd : 0 < d)
    {S : Set ℝ} (hs : ∀ u ∈ S, Speed u) : ContinuousOn (symmetric U a d) S := by
  have hb := Speed.cont_back d hs
  have hl := Speed.cont_live d hs
  have h₁ := U.continuous_run left_pc (continuousOn_const (c := a)) hb fun u hu =>
    ⟨((hs u hu).retreat hd).le,(hf.parts hd (hs _ hu)).1⟩
  have h₂ := U.continuous_run right_pc h₁ hl fun u hu =>
    ⟨((hs u hu).live_pos hd).le,((hf.parts hd (hs _ hu)).2.1.mono
      (le_add_of_nonneg_right ((hs _ hu).retreat hd).le))⟩
  exact U.continuous_run left_pc h₂ hb fun u hu =>
    ⟨((hs u hu).retreat hd).le,(hf.parts hd (hs _ hu)).2.2⟩
end Room.Fits

namespace EndArcs
variable (p : EndArcs F a b d u)

def trip : Trip F End a b :=
  .cons (Or.inl rfl) p.first (.cons (Or.inr rfl) p.up (.cons (Or.inl rfl) p.last (.nil b)))

theorem time (hu : Speed u) : p.trip.time = duration u d := by
  simp only [trip,Trip.time,p.hf,p.hu,p.hl,add_zero,← add_assoc,hu.total]

theorem pieces : p.trip.pieces .ends = 1 := by
  simp [trip,Trip.pieces,Trip.plus]

theorem active (f : State → ℝ) : p.trip.active f = p.up.integral f := by
  norm_num [trip,Trip.active,Trip.total,Leg.integral_mul,Leg.integral_const,wt]

theorem on {P : State → Prop} (h : p.trip.On P) :
    p.first.On P ∧ p.up.On P ∧ p.last.On P :=
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem nodes (hu : Speed u) (h : p.trip.On (fun q => ‖q‖ ≤ J.r)) :
    p.c.1 = a.1-backTime u d ∧ p.q.1 = a.1-backTime u d+live u d ∧ b.1 = a.1+d := by
  obtain ⟨h₁,h₂,h₃⟩ := p.on h
  have e₁ := J.ray_end left_pc h₁
  have e₂ := J.ray_end right_pc h₂
  have e₃ := J.ray_end left_pc h₃
  rw [p.hf] at e₁
  rw [p.hu] at e₂
  rw [p.hl] at e₃
  exact ⟨by linarith,by linarith,by linarith [hu.net d]⟩

theorem driven (hu : Speed u) (hc : Cell R d a.1) (hf : U.Fits a (8*d)) :
    Driven J .ends 54 d p.trip := by
  have ht := (p.time hu).le.trans (hu.time hc.step).2
  have hs := hf.local_data p.trip end_pc ht
  have hx : p.trip.On (fun q => |q.1| ≤ 9*extent a.1 d) :=
    (J.radius p.trip end_pc hs).imp fun _ h => by
      linarith only [h,ht,hc.span,show |a.1| ≤ extent a.1 d from le_max_left _ _]
  intro E W hw
  apply (J.e_swing p.trip end_pc hs hx hw).imp
  intro q h
  rw [spread,Kind.degree,pow_one]
  linarith only [h,mul_le_mul_of_nonneg_left ht hc.positive.le]

end EndArcs

end Switching.Two
