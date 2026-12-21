module
public import MCSSStatementBase

public import PaperSpacing
public import AttainPCProfile

@[expose] public section

/-! One positive constant-amplitude leg matching two prescribed
values of the scalar comparison. Its projected word carries no third
coordinate. The auxiliary leg records the estimates used in shooting. -/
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


def dropHeight (p : Leg (shadow F) u a₀ b₀) :
    Leg (scalar F) u (planeProj a₀) (planeProj b₀) where
  h := p.h
  pos := p.pos
  g := fun t => planeProj (p.g t)
  start := by rw [p.start]
  finish := by rw [p.finish]
  cont := p.cont.fst.prodMk (p.cont.snd.fst.prodMk continuousOn_const)
  ode := by
    intro t ht
    rw [scalar_act]
    exact (p.dx t ht).prodMk ((p.dy t ht).prodMk (hasDerivAt_const t (0:ℝ)))

structure Straight (J : Shape F k) (P B L x y e₀ e₁ : ℝ) where
  u : ℝ
  z : ℝ
  leg : Leg (shadow F) u (x,e₀,0) (y,e₁,z)
  speed : Speed u
  near : |J.v x-u| ≤ band B*(y-x)
  time : leg.h = duration u (y-x)
  trial : Trial .interval k P B L (y-x) (x,e₀,0)
  bounds : leg.On
    (TrialBound J.comparison .interval P B (straightCap B) L (y-x) (x,e₀,0))

theorem straight_exists (J : Shape F k) (P : ℝ) (hB : 0 < B) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {x y e₀ e₁}, Two.Grid .interval k P L (y-x) →
      Cell L (y-x) x → |e₀| ≤ B*extent x (y-x)*(y-x)^2 →
      |e₁| ≤ B*extent x (y-x)*(y-x)^2 → Nonempty (Straight J P B L x y e₀ e₁) := by
  obtain ⟨U⟩ := room_exists J.comparison
  filter_upwards [small_pos,pc_cell U P hB one_pos] with L hL hs x y e₀ e₁ hg hc he hf
  have ht : Trial .interval k P B L (y-x) (x,e₀,0) :=
    ⟨hg,hc,he,by simp [pow_nonneg hL.le]⟩
  obtain ⟨⟨v,w,z⟩,u,p,hu,_,hv,hp,hx,hy,hq⟩ := hs ht hf
  change v = x+(y-x) at hx
  change w = e₁ at hy
  rw [add_sub_cancel] at hx
  subst v w
  exact ⟨u,z,p,hu,hv,hp,ht,hq⟩

namespace Straight
variable (S : Straight J P B L x y e₀ e₁)

def piece : Leg (scalar F) S.u (x,e₀,0) (y,e₁,0) := dropHeight S.leg
def word := S.piece.trip (C := PC) S.speed.pc

theorem one : S.word.len = 1 := rfl
theorem physical : S.word.time = duration S.u (y-x) := by
  rw [word,Leg.trip_time]
  exact S.time

theorem active : S.word.clock = live S.u (y-x) := by
  rw [word,Leg.trip,Trip.clock_cons,show S.piece.h = duration S.u (y-x) from S.time]
  change wt S.u * _ + 0 = _
  rw [add_zero]
  rfl

theorem energy : S.word.energy = wt S.u*S.leg.integral errSq := by
  rw [word,Leg.trip,Trip.energy,Trip.active_cons]
  change _ + 0 = _
  rw [add_zero]
  rfl

end Straight

end Switching.Two.Paper
