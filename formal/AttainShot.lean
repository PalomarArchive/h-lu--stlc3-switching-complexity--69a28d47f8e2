module
public import MCSSStatementBase

public import AttainPCProfile

@[expose] public section

/-! Common cell interface. For endpoint control there is one active leg
between the two retreats. With the segment alphabet there is a single leg
and its energy is weighted by its constant active fraction. -/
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

def nodeCap : Kind → ℝ
  | .ends => 1
  | .interval => A.offsetCap
def driveCap : Kind → ℝ
  | .ends => 54
  | .interval => straightCap A.offsetCap
def mark : Kind → ℝ → ℝ → ℝ
  | .ends => fun _ _ => 0
  | .interval => A.offset
def Node (i : Kind) (x d z : ℝ) := z = 0 ∨ z = A.mark i x d
def errCap (i : Kind) := driftCap (A.nodeCap i) (A.driveCap i)
def shiftCap (i : Kind) (H : ℝ) := stepCap J H (A.nodeCap i) (A.driveCap i)

theorem node_pos (i : Kind) : 0 < A.nodeCap i := by
  cases i
  · exact one_pos
  · exact A.offset_pos
theorem drive_pos (i : Kind) : 0 < A.driveCap i := by
  cases i
  · norm_num [driveCap]
  · exact straight_pos A.offset_pos
theorem err_pos (i : Kind) : 0 < A.errCap i := drift_pos (A.node_pos i) (A.drive_pos i)
theorem shift_pos (i : Kind) (H : ℝ) : 0 < A.shiftCap i H := step_pos _ _ _ _

variable {A} in
theorem Node.bound (h : A.Node i x d z) (hx : |x| ≤ r) (hd : 0 < d) :
    |z| ≤ A.nodeCap i*r*d^i.degree := by
  have hr := (abs_nonneg _).trans hx
  have hb := A.node_pos i
  rcases h with rfl|rfl
  · rw [abs_zero]; positivity
  cases i
  · rw [mark,abs_zero]; positivity
  · exact A.offset_le hx

variable {A} in
theorem Node.zero (h : A.Node .ends x d z) : z = 0 := h.elim id id
end Jet

structure Shot (A : Jet J) (i : Kind) (H R d ε : ℝ) (a : State) (z : ℝ) where
  b : State
  w : Trip F i.allows a b
  x : b.1 = a.1+d
  e : b.2.1 = z
  u : ℝ
  speed : Speed u
  near : |u-J.v 0| ≤ ε
  time : w.time = duration u d
  pieces : w.pieces i = 1
  tube : w.On (TrialBound J i H (A.nodeCap i) (A.driveCap i) R d a)
  s : ℝ
  c : State
  q : State
  p : Leg F s c q
  pc : PC s
  mass : wt s*p.h = activeFactor u*d
  active : ∀ f : State → ℝ, w.active f = wt s*p.integral f
  inheritOn : ∀ P, w.On P → p.On P
  model : ℝ → ℝ
  cont : Continuous model
  cost : A.β*wt s*(∫ t in (0:ℝ)..p.h, (model t)^2) = A.K i*a.1^2*(activeFactor u)^i.j*d^i.j
  good : a.2.1 = A.mark i a.1 d → z = A.mark i (a.1+d) d →
    ∀ t ∈ Icc 0 p.h, |(p.g t).2.1-model t| ≤ ε*R*d^i.degree

theorem Jet.shoot (A : Jet J) (U : Room J) (i : Kind) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a : State} {d z : ℝ}, Grid i k H R d → Cell R d a.1 →
      |a.2.2| ≤ R^(2*k) → A.Node i a.1 d a.2.1 → A.Node i (a.1+d) d z →
      Nonempty (Shot A i H R d ε a z) := by
  cases i with
  | ends =>
    filter_upwards [end_cell U H he,EndArcs.profile J H he] with R hm hp a d z hg hc hw ha hz
    have ht : Trial .ends k H 1 R d a :=
      ⟨hg,hc,ha.bound (le_max_left _ _) hg.pos,hw⟩
    obtain ⟨b,u,p,hu,hn,hx,hy,hq⟩ := hm ht ha.zero
    refine ⟨⟨b,p.trip,hx,hy.trans hz.zero.symm,u,hu,hn,p.time hu,p.pieces,hq,
      1,p.c,p.q,p.up,right_pc,?_,?_,fun _ h => (p.on h).2.1,
      Profile.linear (-J.k₁*a.1) p.up.h,by unfold Profile.linear; fun_prop,?_,?_⟩⟩
    · rw [p.hu,live_factor,show wt 1 = 1 by norm_num [wt],one_mul]
    · intro f
      rw [show wt 1 = 1 by norm_num [wt],one_mul]
      exact p.active f
    · rw [Profile.lCost,p.hu,live_factor,show wt 1 = 1 by norm_num [wt]]
      norm_num [K,Kind.j,Kind.power]; ring
    · intro _ _ t ht'
      simpa [Kind.degree] using hp p ht hu ha.zero hy hq t ht'
  | interval =>
    filter_upwards [pc_cell U H A.offset_pos he,A.pc_profile H he]
      with R hm hp a d z hg hc hw ha hz
    have ht : Trial .interval k H A.offsetCap R d a :=
      ⟨hg,hc,ha.bound (le_max_left _ _) hg.pos,hw⟩
    obtain ⟨b,u,p,hu,hn,hv,ht',hx,hy,hq⟩ := hm ht (hz.bound (le_max_right _ _) hg.pos)
    refine ⟨⟨b,p.trip (C := PC) hu.pc,hx,hy,u,hu,hn,(p.trip_time _).trans ht',rfl,⟨hq,hq.right⟩,
      u,a,b,p,hu.pc,?_,?_,fun _ h => h.1,
      Profile.quadratic (A.k₂*(wt u)^2*a.1) p.h,by unfold Profile.quadratic; fun_prop,?_,?_⟩⟩
    · rw [ht']; exact live_factor u d
    · intro f
      simp only [Leg.trip,Trip.active,Trip.total,Leg.integral_mul,add_zero]
    · rw [Profile.qCost,ht',mul_assoc (A.K _*_) ((activeFactor u)^_),← mul_pow,← live_factor]
      norm_num [live,K,Kind.j,Kind.power]; ring
    · intro h₀ h₁
      exact hp p ht hu hv ht' h₀ (hy.trans h₁) hq

end Switching.Two
