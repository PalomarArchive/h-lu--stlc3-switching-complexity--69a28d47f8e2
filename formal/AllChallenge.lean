module
public import Mathlib
/-! Exact statement interface for the eight numbered results of the 19-page switching-counts paper. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Metric MeasureTheory
open scoped Topology Matrix.Norms.Operator Asymptotics ENNReal NNReal
namespace Switching
abbrev State := ℝ × ℝ × ℝ
def sgn (b : Bool) : ℝ := if b then 1 else -1
end Switching
namespace Switching.Two
abbrev Pair := Bool → State → State
abbrev Alphabet := ℝ → Prop
def End : Alphabet := fun u => u = -1 ∨ u = 1
def PC : Alphabet := fun u => -1 ≤ u ∧ u ≤ 1
def wt (u : ℝ) := (1+u)/2
def act (F : Pair) (u : ℝ) (a : State) :=
  (1-wt u) • F false a + wt u • F true a
@[simp] theorem act_left (F : Pair) (a : State) : act F (-1) a = F false a := by
  norm_num [act,wt]

@[simp] theorem act_right (F : Pair) (a : State) : act F 1 a = F true a := by
  norm_num [act,wt]

theorem convex_segment (F : Pair) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    PC (2*p-1) ∧ ∀ a, act F (2*p-1) a = (1-p) • F false a + p • F true a := by
  obtain ⟨h1,h2⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, fun a => by
    rw [act, show wt (2*p-1) = p by unfold wt; ring]⟩

theorem wt_mem {u : ℝ} (h : PC u) : wt u ∈ Icc (0:ℝ) 1 := by
  rcases h with ⟨h1,h2⟩
  unfold wt
  constructor <;> linarith
structure Leg (F : Pair) (u : ℝ) (a b : State) where
  h : ℝ
  pos : 0 < h
  g : ℝ → State
  start : g 0 = a
  finish : g h = b
  cont : ContinuousOn g (Icc 0 h)
  ode : ∀ s ∈ Ioo 0 h, HasDerivAt g (act F u (g s)) s
inductive Trip (F : Pair) (C : Alphabet) : State → State → Type
  | nil (a : State) : Trip F C a a
  | cons {a b c : State} {u : ℝ} (allowed : C u) (leg : Leg F u a b)
     (tail : Trip F C b c) : Trip F C a c
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}
def Leg.On (s : Leg F u a b) (P : State → Prop) : Prop :=
  ∀ t ∈ Icc 0 s.h, P (s.g t)
namespace Trip
def time : {a b : State} → Trip F C a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons _ s w => s.h + w.time
def len : {a b : State} → Trip F C a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ w => w.len + 1
def labels : {a b : State} → Trip F C a b → List ℝ
  | _, _, .nil _ => []
  | _, _, .cons (u := u) _ _ w => u :: w.labels
def On : {a b : State} → Trip F C a b → (State → Prop) → Prop
  | _, _, .nil a, P => P a
  | _, _, .cons _ s w, P => s.On P ∧ w.On P
end Trip
def reach (F : Pair) (C : Alphabet) (T : ℝ) (N : ℕ) : Set State :=
  {b | ∃ w : Trip F C 0 b, 0 < w.len ∧ w.len ≤ N+1 ∧ w.time < T}
def STLC (F : Pair) (C : Alphabet) :=
  ∀ T : ℝ, 0 < T → (0 : State) ∈ interior (⋃ N : ℕ, reach F C T N)
def UniformBound (F : Pair) (C : Alphabet) :=
  ∃ N : ℕ, ∀ T : ℝ, 0 < T → (0 : State) ∈ interior (reach F C T N)
def Blocked (F : Pair) (C : Alphabet) :=
  ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F C δ N
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {u : ℝ} {k : ℕ} {r M : ℝ}
structure Shape (F : Pair) (k : ℕ) where
  order : 4 ≤ k
  smooth : ∀ i, ContDiffAt ℝ 1 (F i) 0
  r : ℝ
  pos : 0 < r
  M : ℝ
  big : 100 ≤ M
  B : ℝ → ℝ
  v : ℝ → ℝ
  localB : ∀ x, |x| ≤ r → ContinuousAt B x ∧ B x ∈ Icc (1:ℝ) 3
  localv : ∀ x, |x| ≤ r → ContinuousAt v x ∧ v x ∈ Icc (1/4:ℝ) (3/4)
  slope : ∀ x y, |x| ≤ r → |y| ≤ r →
    |x-y|/100 ≤ |v x-v y| ∧ |v x-v y| ≤ 10*|x-y|
  dx : ∀ u, PC u → ∀ q, ‖q‖ ≤ r → (act F u q).1 = u
  horiz : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    |(act F u q).2.1 - q.1*B q.1*(v q.1-u)| ≤ M*(|q.2.1| + |q.2.2|)
  low : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    wt u*q.2.1^2/8 - M*(|q.1|^(2*k) + |q.2.2|) ≤ (act F u q).2.2
  high : ∀ u, PC u → ∀ q, ‖q‖ ≤ r →
    (act F u q).2.2 ≤ wt u*(M*q.2.1^2 - |q.1|^(2*k)/8) +
      M*(|q.1|^(2*k+1) + |q.2.1|^(k+1) + |q.2.2|)
end Switching.Two
namespace Switching.Two
inductive Kind where
  | ends
  | interval
namespace Kind
def allows : Kind → Alphabet
  | ends => End
  | interval => PC
def power : Kind → ℕ
  | ends => 2
  | interval => 4
end Kind
end Switching.Two
namespace Switching.Two
variable {k : ℕ}
def timePower (k : ℕ) (i : Kind) := 2*k-(i.power+2)
end Switching.Two
namespace Switching
def euclidean (r : ℝ) : Set State :=
  {q | q.1^2+q.2.1^2+q.2.2^2 < r^2}
def radii (S : Set State) : Set ℝ := {r | r = 0 ∨ (0 < r ∧ euclidean r ⊆ S)}
def inradius (S : Set State) := sSup (radii S)
end Switching
namespace Switching.Two
variable {F G : Pair} {C D : Alphabet}
def allReach (F : Pair) (C : Alphabet) (T : ℝ) := ⋃ N : ℕ, reach F C T N
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C D : Alphabet} {a b c : State} {k : ℕ} {i : Kind} {T : ℝ} {N : ℕ}
def minimum (F : Pair) (C : Alphabet) (T : ℝ) :=
  sInf {N : ℕ | (0:State) ∈ interior (reach F C T N)}
def fullRadius (F : Pair) (C : Alphabet) (T : ℝ) :=
  inradius (allReach F C T)
def gamma (k : ℕ) (i : Kind) : ℝ := (timePower k i:ℝ) / i.power
def OrderLaw (F : Pair) (C : Alphabet) (g : ℝ) (p : ℕ) : Prop :=
  ∃ l L c D : ℝ, 0 < l ∧ 0 < L ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ T in 𝓝[>] 0,
    (minimum F C T:ℝ)*T^g ∈ Icc l L ∧
    fullRadius F C T ∈ Icc (c*T^p) (D*T^p) ∧
    (∃ N : ℕ, (N:ℝ)*T^g ≤ L ∧ euclidean (c*T^p) ⊆ reach F C T N) ∧
    ∀ N : ℕ, (N:ℝ)*T^g < l → ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F C T N
end Switching.Two
namespace Switching.Two
variable {F G : Pair}
structure Shear where
  S : ℝ → ℝ
  H : ℝ → ℝ
  P : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  S0 : S 0 = 0
  P0 : P 0 0 = 0
  cs : ContDiff ℝ 1 S
  ch : ContDiff ℝ 1 H
  cp : ContDiff ℝ 1 (Function.uncurry P)
  ca : ContDiff ℝ 1 (Function.uncurry A)
  cb : ContDiff ℝ 1 (Function.uncurry B)
  ds : ∀ {f : ℝ → ℝ} {t r : ℝ}, HasDerivAt f r t →
    HasDerivAt (fun z => S (f z)) (H (f t) * r) t
  dp : ∀ {f g : ℝ → ℝ} {t r s : ℝ}, HasDerivAt f r t → HasDerivAt g s t →
    HasDerivAt (fun z => P (f z) (g z)) (A (f t) (g t)*r+B (f t) (g t)*s) t
namespace Shear
variable (J : Shear)
def back (q : State) : State :=
  (q.1,q.2.1+J.S q.1,q.2.2+J.P q.1 q.2.1)
def push (q v : State) : State :=
  (v.1,v.2.1-J.H q.1*v.1,v.2.2-J.A q.1 q.2.1*v.1-J.B q.1 q.2.1*(v.2.1-J.H q.1*v.1))
def normal (F : Pair) (ω : State → ℝ) : Pair :=
  fun i q => (ω q)⁻¹ • J.push q (F i (J.back q))
end Shear
end Switching.Two
namespace Switching.Two
namespace Affine
def fields : Pair
  | false, (x,y,z) => (-1+87*z,x+(13*y+97*z)/2,-x-y/2+53*z/2)
  | true,  (x,y,z) => (1-87*z,x-(5*y+81*z)/2,x+y/2-49*z/2)
end Affine
end Switching.Two
namespace Switching.Two
namespace Quadratic
def fields : Pair
  | false, (x,_,_) => (-1,0,-3*x^2)
  | true, (x,y,z) => (1,x+(x+y/2)^2,3*x^2+2*x*y+y^2+(x+y)*z-z^2/4)
def S (x : ℝ) := x^2+x^3/2-x^4/4
end Quadratic
end Switching.Two
namespace Switching.Two
namespace Family
variable (k : ℕ)
def fields : Pair
  | false, _ => (-1,0,0)
  | true, (x,y,_) => (1,x+x^2,(y-x^2)^2-x^(2*k))
end Family
end Switching.Two
namespace Switching.Two
variable {F G : Pair}
def Counterexamples (F : Pair) : Prop :=
  (∀ j q, AnalyticAt ℝ (F j) q) ∧ F false 0 ≠ F true 0 ∧ act F 0 0 = 0 ∧
  STLC F End ∧ STLC F PC ∧ Blocked F End ∧ Blocked F PC ∧
  ¬ UniformBound F End ∧ ¬ UniformBound F PC
def Theorem11 (F : Pair) : Prop :=
  Counterexamples F ∧ OrderLaw F End 2 9 ∧ OrderLaw F PC (1/2) 9
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ} {h t r s x y z R L ε : ℝ} {f g : State → ℝ} {φ ψ : ℝ → State → ℝ}
namespace Leg
variable (v : Leg F u a b)
def integral (f : State → ℝ) : ℝ := ∫ s in 0..v.h, f (v.g s)
end Leg
namespace Trip
def total : {a b : State} → Trip F C a b → (ℝ → State → ℝ) → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons (u := u) _ v w, φ => v.integral (φ u)+w.total φ
def active (w : Trip F C a b) (f : State → ℝ) := w.total (fun u q => wt u*f q)
end Trip
end Switching.Two
namespace Switching.Two
variable {k : ℕ} {i : Kind}
namespace Kind
def j (i : Kind) := i.power+1
def m : Kind → ℝ
  | .ends => 2
  | .interval => 1
def α (i : Kind) : ℝ := 2/(i.j:ℝ)
end Kind
def Astar (ν : ℝ) (i : Kind) := (ν/2)^i.α/(1+i.α)
def Bstar (ν : ℝ) (k : ℕ) := (ν/2)^(2*k)/(2*(k:ℝ)+1)
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C D : Alphabet} {a b c : State}
def errSq (q : State) := q.2.1^2
namespace Trip
def energy (w : Trip F C a b) := w.active errSq
end Trip
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}
def liveCharge (u : ℝ) : ℕ := if u = -1 then 0 else 1
namespace Trip
def liveCount : {a b : State} → Trip F C a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (u := u) _ _ w => w.liveCount + liveCharge u
end Trip
end Switching.Two
namespace Switching.Two
variable {a b c : State} {h t r s x y z R L ε : ℝ}
def radiusProfile (r c : ℝ) (p : ℕ) (x : ℝ) :=
  if x ≤ 0 then 0 else r * max 0 (1-(c/x)^p)
end Switching.Two
namespace Switching.Two
variable {k : ℕ} {i : Kind}
namespace Family
def radiusConstant (k : ℕ) := (1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)/2^(2*k+1)
def switchConstant (k : ℕ) (i : Kind) (K : ℝ) :=
  i.m*2^(gamma k i)*(K*((1/4:ℝ)^i.α/(1+i.α))^i.j/
    ((1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)))^((i.power:ℝ)⁻¹)
end Family
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {i : Kind} {t r s x y z R L ε : ℝ} {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
structure NegativeWords (F : Pair) (i : Kind) where
  z : ℕ → ℝ
  L : ℕ → ℝ
  trip : (n : ℕ) → Trip F i.allows 0 (0,0,z n)
  neg : ∀ n, z n < 0
  time : ∀ n, (trip n).time = 2*L n
  small : Tendsto L atTop (𝓝[>] 0)
namespace NegativeWords
variable (S : NegativeWords F i)
def sub {σ : ℕ → ℕ} (hσ : StrictMono σ) : NegativeWords F i where
  z := S.z ∘ σ
  L := S.L ∘ σ
  trip n := S.trip (σ n)
  neg n := S.neg (σ n)
  time n := S.time (σ n)
  small := S.small.comp hσ.tendsto_atTop
end NegativeWords
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C : Alphabet} {a b c : State} {t r s x y z R L ε : ℝ}
namespace Trip
def Peak (w : Trip F C a b) (r : ℝ) : Prop :=
  w.On (fun q => |q.1| ≤ r) ∧ ∀ t, w.On (fun q => |q.1| ≤ t) → r ≤ t
end Trip
end Switching.Two
namespace Switching.Two
variable {F G : Pair}
def planeProj (q : State) : State := (q.1,q.2.1,0)
def shadow (F : Pair) : Pair := fun j q => F j (planeProj q)
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ} {t r s x y z R L ε : ℝ} {a' b' c' : State}
namespace Trip
inductive Paired {F G : Pair} {C : Alphabet} (P : State → State → Prop) :
    {a b a' b' : State} → Trip F C a b → Trip G C a' b' → Prop where
  | nil {a a' : State} (ha : P a a') : Paired P (.nil a) (.nil a')
  | cons {a b c a' b' c' : State} {u : ℝ} {hu : C u}
      {s : Leg F u a b} {s' : Leg G u a' b'} {w : Trip F C b c} {w' : Trip G C b' c'}
      (ht : s.h = s'.h) (hs : ∀ t ∈ Icc 0 s.h, P (s.g t) (s'.g t))
      (hw : Paired P w w') : Paired P (.cons hu s w) (.cons hu s' w')
end Trip
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {C : Alphabet} {a b c : State} {a' b' c' : State}
abbrev Synchronized (w : Trip F C 0 b) (w' : Trip (shadow F) C 0 b') :=
  Trip.Paired (fun q q' => q.1 = q'.1) w w'
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {i : Kind} {t r s x y z R L ε : ℝ} {H D₀ δ η ξ ν β d T : ℝ} {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ} {a' b' c' : State}
namespace NegativeWords
variable {S : NegativeWords F i}
def ScalarEnergy (S : NegativeWords F i) (β : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ b', ∃ w' : Trip (shadow F) i.allows 0 b',
    Synchronized (S.trip n) w' ∧ E n = β*w'.energy
def cost (S : NegativeWords F i) (E : ℕ → ℝ) (n : ℕ) :=
  ((S.trip n).liveCount:ℝ)^i.power*E n/(S.L n)^(i.j+2)
end NegativeWords
end Switching.Two
namespace Switching.Physical
open Two
variable {f : State → State} {a b c : State} {u v h d T : ℝ}
def Segment (f : State → State) (h : ℝ) (a b : State) : Prop :=
  0 < h ∧ ∃ g : ℝ → State, g 0 = a ∧ g h = b ∧
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t
end Switching.Physical
namespace Switching.Physical
open Two
variable {ι : Type} {V : ι → State → State} {a b c : State} {u v h d T : ℝ} {N : ℕ} {j j' : ι} {w w' : List (ι × ℝ)}
def duration : List (ι × ℝ) → ℝ
  | [] => 0
  | (_,d) :: w => d+duration w
def Path (V : ι → State → State) : List (ι × ℝ) → State → State → Prop
  | [], a, b => a = b
  | (j,d) :: w, a, b => ∃ c, Segment (V j) d a c ∧ Path V w c b
def segments (V : ι → State → State) (T : ℝ) (N : ℕ) : Set State :=
  {b | ∃ w, w ≠ [] ∧ w.length ≤ N+1 ∧ duration w < T ∧ Path V w 0 b}
def all (V : ι → State → State) (T : ℝ) := ⋃ N : ℕ, segments V T N
def controllable (V : ι → State → State) :=
  ∀ T, 0 < T → (0 : State) ∈ interior (all V T)
def uniform (V : ι → State → State) :=
  ∃ N, ∀ T, 0 < T → (0 : State) ∈ interior (segments V T N)
variable [DecidableEq ι]
def changes : List (ι × ℝ) → ℕ
  | [] => 0
  | [_] => 0
  | (j,_) :: (j',d) :: w => (if j = j' then 0 else 1)+changes ((j',d)::w)
def reach (V : ι → State → State) (T : ℝ) (N : ℕ) : Set State :=
  {b | ∃ w, w ≠ [] ∧ changes w ≤ N ∧ duration w < T ∧ Path V w 0 b}
end Switching.Physical
namespace Switching.Physical
open Two
variable {ι : Type} {V : ι → State → State} {F : Pair} {C : Alphabet} {u v h d T : ℝ} {j j' : ι}
abbrev Weight := Icc (0:ℝ) 1
def blend (F : Pair) (p : Weight) (q : State) :=
  (1-p.val) • F false q + p.val • F true q
structure Coding (V : ι → State → State) (F : Pair) (C : Alphabet) where
  code : ι → ℝ
  allowed : ∀ j, C (code j)
  onto : ∀ u, C u → ∃ j, code j = u
  action : ∀ j, V j = act F (code j)
def discrete (F : Pair) : Coding F F End where
  code := sgn
  allowed j := by cases j <;> simp [sgn,End]
  onto u hu := by
    rcases hu with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  action j := by funext q; cases j <;> simp [sgn]
def interval (F : Pair) : Coding (blend F) F PC where
  code p := 2*p.val-1
  allowed p := (convex_segment F p.property).1
  onto u hu := ⟨⟨wt u,wt_mem hu⟩,by dsimp [wt]; ring⟩
  action p := funext fun q => ((convex_segment F p.property).2 q).symm
end Switching.Physical
namespace Switching.Physical
open Two
variable {ι : Type} {V : ι → State → State} {a b c : State} {u v h d T : ℝ} {N : ℕ} {j j' : ι} {w w' : List (ι × ℝ)}
structure Genuine (V : ι → State → State) [DecidableEq ι] : Prop where
  analytic : ∀ j a, AnalyticAt ℝ (V j) a
  unique : ∀ {w a b c}, Path V w a b → Path V w a c → b = c
  count : ∀ T N, reach V T N = segments V T N
  ball : ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ euclidean r ⊆ segments V T N
  missed : ∀ N, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
    ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T N
  stlc : controllable V
  negative : ¬ uniform V
end Switching.Physical
namespace Switching.Two
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ} {H D₀ δ η ξ ν β d T : ℝ} {v : ℝ} {φ : State → State}
def Accurate (F G : Pair) (φ : State → State) : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ {C : Alphabet}, (∀ {u}, C u → PC u) →
    ∀ {b : State} (w : Trip F C 0 b), w.time ≤ δ →
    ∃ v : Trip G C (φ 0) (φ b), v.labels = w.labels ∧ |v.time-w.time| ≤ K*w.time^2
end Switching.Two
namespace Switching.Two
variable {i : Kind}
def unitPrice (i : Kind) (endK pcK : ℝ) := match i with
  | .ends => endK
  | .interval => pcK
end Switching.Two
namespace Switching
namespace Physical
open Two
variable {ι : Type} {V : ι → State → State} {T : ℝ} [DecidableEq ι]
def minimum (V : ι → State → State) (T : ℝ) : ℕ :=
  sInf {N : ℕ | (0:State) ∈ interior (reach V T N)}
def radius (V : ι → State → State) (T : ℝ) (N : ℕ) := inradius (reach V T N)
def fullRadius (V : ι → State → State) (T : ℝ) := inradius (all V T)
end Physical
end Switching
namespace Switching.Physical
open Two
variable {ι : Type} {V : ι → State → State} {u v h d T : ℝ} {N : ℕ} {γ R₀ C₀ x r : ℝ} {k P p : ℕ} [DecidableEq ι]
structure Law (V : ι → State → State) [DecidableEq ι] (γ : ℝ) (P p : ℕ) (R₀ C₀ : ℝ) :
    Prop where
  system : Genuine V
  constants : 0 < R₀ ∧ 0 < C₀
  exact : ∀ T, 0 < T → ∀ N, (0:State) ∈ interior (reach V T N) ↔ minimum V T ≤ N
  switches : Tendsto (fun T : ℝ => (minimum V T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C₀)
  ratio : Tendsto (fun T : ℝ => (minimum V T:ℝ)/(C₀*T^(-γ))) (𝓝[>] 0) (𝓝 1)
  miss : ∀ x : ℝ, x < C₀ → ∀ n : ℝ → ℕ,
    Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
      ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T (n T)
  balls : ∀ᶠ T in 𝓝[>] 0, euclidean (fullRadius V T) ⊆ all V T ∧
    ∀ N, euclidean (radius V T N) ⊆ segments V T N ∧ (0 < radius V T N ↔ minimum V T ≤ N)
  recovery : ∀ x y r : ℝ, C₀ < x → x < y → 0 < r → r < radiusProfile R₀ C₀ p x →
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^γ → euclidean (r*T^P) ⊆ segments V T N
  finite : ∀ x : ℝ, ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
    Tendsto (fun T => radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 (radiusProfile R₀ C₀ p x))
  infinite : ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) atTop →
    Tendsto (fun T => radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 R₀)
  unrestricted : Tendsto (fun T => fullRadius V T/T^P) (𝓝[>] 0) (𝓝 R₀)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
    |radius V T N/T^P-radiusProfile R₀ C₀ p ((N:ℝ)*T^γ)| < ε
end Switching.Physical
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
def minus : Mat := !![0,0,0,0; -1,0,0,87; 0,1,13/2,97/2; 0,-1,-1/2,53/2]
def plus : Mat := !![0,0,0,0; 1,0,0,-87; 0,1,-5/2,-81/2; 0,1,1/2,-49/2]
def forward (r : ℝ) : Mat := exp (r • minus)
def inverse (r : ℝ) : Mat := exp (r • -minus)
def pulled (r : ℝ) : Mat := forward r * plus * inverse r
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {M P : Mat} {r s x η w a b c : ℝ} {i j : Fin 4}
def f (η : ℝ) := -η^2/4-9*η^3/8+474617*η^4/2016
def fp (η : ℝ) := -η/2-27*η^2/8+474617*η^3/504
def read (M : Mat) (i : Fin 4) (η w : ℝ) := M i 0 + η*M i 2 + (w+f η)*M i 3
def space (M : Mat) (η w : ℝ) : State := (read M 1 η w,read M 2 η w,read M 3 η w)
def chart (q : State) := space (inverse q.1) q.2.1 q.2.2
def surface (r η : ℝ) := chart (r,η,0)
def base (η w : ℝ) := 1-87*(w+f η)
def D (r η w : ℝ) := read (pulled r) 1 η w / base η w
def dy (η w : ℝ) := (13*η+97*(w+f η))/2
def dz (η w : ℝ) := (-η+53*(w+f η))/2
def G (r η w : ℝ) := read (pulled r) 2 η w + dy η w * D r η w
def H (r η w : ℝ) := read (pulled r) 3 η w + dz η w * D r η w - fp η*G r η w
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def theta (r h l : ℝ) := 3/2*r^2+h*r^3+l*r^4
def best : ℝ := -2549/16
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v a b c p s g j : E → ℝ} {q : E} {m n : ℕ}
def Expansion (q : E) (u : E → ℝ) (n : ℕ) (a b : E → ℝ) : Prop :=
  ∃ t : E → ℝ, AnalyticAt ℝ t q ∧ ∀ᶠ x in 𝓝 q, a x = b x + (u x)^n*t x
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def curve (r : ℝ) := theta r 19 best
def X (r : ℝ) := (surface r (curve r)).1
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F I : E → E}
structure Tangent (F : E → E) : Prop where
  zero : F 0 = 0
  analytic : AnalyticAt ℝ F 0
  deriv : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0
namespace Tangent
variable (h : Tangent F)
omit [CompleteSpace E] in
include h in
theorem strict : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 := by
  have hd := h.analytic.hasStrictFDerivAt
  rwa [h.deriv.fderiv] at hd
def inv := h.strict.localInverse F (ContinuousLinearEquiv.refl ℝ E) 0
end Tangent
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {q v : State}
def change (q : State) := ((chart q).1,q.2)
theorem change_tangent : Tangent change := by sorry
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
def back := chart ∘ change_tangent.inv
def clock (p : State) := 1-87*(back p).2.2
def speedG (p : State) :=
  G (change_tangent.inv p).1 p.2.1 p.2.2 / clock p
def speedH (p : State) :=
  H (change_tangent.inv p).1 p.2.1 p.2.2 / clock p
def modes : Pair
  | false, _ => (-1,0,0)
  | true, p => (1,speedG p,speedH p)
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
theorem X_tangent : Tangent X := by sorry
def χ := X_tangent.inv
def ψ (x : ℝ) := curve (χ x)
end Switching.Two.Affine.Flow
namespace Switching.Two.Affine.Flow
open Matrix NormedSpace
variable {u v : ℝ → ℝ} {a b c d ν ν₁ : ℝ}
def cancelRatio (u v : ℝ → ℝ) (x : ℝ) := dslope u 0 x / dslope v 0 x
structure Speed (u v : ℝ → ℝ) (ν ν₁ : ℝ) : Prop where
  analytic : AnalyticAt ℝ (cancelRatio u v) 0
  expansion : Expansion 0 id 2 (cancelRatio u v) (fun x => ν+ν₁*x)
  at_zero : cancelRatio u v 0 = ν
  derivative : HasDerivAt (cancelRatio u v) ν₁ 0
  equation : ∀ᶠ x in 𝓝 (0:ℝ), u x = cancelRatio u v x * v x
  removable : ∀ᶠ x in 𝓝[≠] (0:ℝ), v x ≠ 0 ∧ cancelRatio u v x = u x / v x
end Switching.Two.Affine.Flow
namespace Switching.Two.Paper
open Affine.Flow
structure Normal (F M : Pair) (φ ξ : State → State) (ω : State → ℝ)
    (g H : ℝ → ℝ → ℝ) : Prop where
  out : Affine.Flow.Tangent φ
  back : Affine.Flow.Tangent ξ
  left : ∀ᶠ q in 𝓝 (0:State), ξ (φ q) = q
  right : ∀ᶠ q in 𝓝 (0:State), φ (ξ q) = q
  abscissa : ∀ᶠ q in 𝓝 (0:State), (φ q).1 = q.1 ∧ (ξ q).1 = q.1
  axis : ∀ᶠ z in 𝓝 (0:ℝ), φ (0,0,z) = (0,0,z) ∧ ξ (0,0,z) = (0,0,z)
  clock : AnalyticAt ℝ ω 0
  unit : ω 0 = 1
  positive : ∀ᶠ p in 𝓝 (0:State), 0 < ω p
  push : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ φ p (F j p) = ω (φ p) • M j (φ p)
  pull : ∀ᶠ p in 𝓝 (0:State), ∀ j, fderiv ℝ ξ p (ω p • M j p) = F j (ξ p)
  accuracy : Accurate F M φ ∧ Accurate M F ξ
  smooth : ∀ j, AnalyticAt ℝ (M j) 0
  horizontal : AnalyticAt ℝ (Function.uncurry g) 0
  vertical : AnalyticAt ℝ (Function.uncurry H) 0
  rates : ∃ a b : State → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧
    ∀ᶠ p in 𝓝 (0:State), ∀ u, act M u p =
      (u,wt u*(g p.1 p.2.1 + a p*p.2.2),wt u*(H p.1 p.2.1 + b p*p.2.2))
structure Data (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  order : 4 ≤ k
  signs : 0 < c ∧ ν ∈ Ioo (0:ℝ) 1 ∧ ν₁ ≠ 0 ∧ 0 < β ∧ 0 < d
  curve : AnalyticAt ℝ ψ 0
  leading : Expansion 0 id 3 ψ (fun x => c*x^2)
  slope : g 0 0 = 0 ∧ deriv (fun x => g x 0) 0 = 2*c*ν
  speed : Affine.Flow.Speed (fun x => g x (ψ x)) (deriv ψ) ν ν₁
  value : Expansion 0 id (2*k+1) (fun x => H x (ψ x)) (fun x => -d*x^(2*k))
  minimum : Expansion 0 id (k+1) (fun x => deriv (H x) (ψ x)) (fun _ => 0)
  curvature : deriv (deriv (H 0)) 0 = 2*β
end Switching.Two.Paper
namespace Switching.Two.Paper
open Affine.Flow
namespace Poly
def ψ (x : ℝ) := x^2
end Poly
end Switching.Two.Paper
namespace Switching.Two.Paper
open Affine.Flow
namespace Quad
def P (x y : ℝ) := x^3+y^2
def shift : Shear where
  S _ := 0
  H _ := 0
  P := P
  A x _ := 3*x^2
  B _ y := 2*y
  S0 := rfl
  P0 := by norm_num [P]
  cs := contDiff_const
  ch := contDiff_const
  cp := by unfold Function.uncurry P; fun_prop
  ca := by unfold Function.uncurry; fun_prop
  cb := by unfold Function.uncurry; fun_prop
  ds := by intro f t r _; simp; exact hasDerivAt_const _ _
  dp := by
    intro f g t r s hf hg
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! (hf.pow 3).add (hg.pow 2)
def modes := shift.normal Quadratic.fields (fun _ => 1)
end Quad
end Switching.Two.Paper
namespace Switching.Two.Paper
open Affine.Flow
variable {F M G : Pair} {ψ : ℝ → ℝ}
def slide (ψ : ℝ → ℝ) (p : State) : State := (p.1,p.2.1+ψ p.1,p.2.2)
def centered (M : Pair) (ψ : ℝ → ℝ) : Pair := fun j p =>
  let v := M j (slide ψ p)
  (v.1,v.2.1-deriv ψ p.1*v.1,v.2.2)
end Switching.Two.Paper
namespace Switching.Two.Paper
open Affine.Flow
variable {c ν ν₁ β d : ℝ}
open NegativeWords
def price (c ν ν₁ β : ℝ) (i : Kind) :=
  unitPrice i (β*(2*c*(1-ν))^2/12) (β*(2*c*ν*ν₁)^2/720)
end Switching.Two.Paper
namespace Switching
open Two
variable {ι : Type} {V : ι → State → State} {F G : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {w w' : List (ι × ℝ)}
namespace Two.Trip
def schedule : {a b : State} → Trip F C a b → List (ℝ × ℝ)
  | _,_,.nil _ => []
  | _,_,.cons (u := u) _ v w => (u,v.h)::w.schedule
end Two.Trip
namespace Physical
namespace Coding
variable (B : Coding V F C)
def convertWord (w : List (ι × ℝ)) : List (ℝ × ℝ) :=
  w.map fun p => (B.code p.1,p.2)
end Coding
end Physical
end Switching
namespace Switching.Two
variable {F G : Pair} {k n : ℕ} {i : Kind} {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {S : NegativeWords F i}
namespace NegativeWords
def countScale (S : NegativeWords F i) (k : ℕ) (n : ℕ) :=
  ((S.trip n).liveCount:ℝ)*(S.L n)^(gamma k i)
end NegativeWords
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {C : Alphabet} {u s t : ℝ} {a b c a' b' c' : State} {v : Leg F u a b} {w : Trip F C a b}
namespace Trip
/-- Right-hand convention, also after an initial or terminal string of jumps. -/
def read : {a b : State} → Trip F C a b → ℝ → State
  | a, _, .nil _, _ => a
  | _, _, .cons (u := u) _ v w, s =>
    if s < wt u*v.h then v.g (s/wt u) else w.read (s-wt u*v.h)
end Trip
end Switching.Two
namespace Switching.Two
variable {F G : Pair} {k n : ℕ} {i : Kind} {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {S : NegativeWords F i} {u s t : ℝ}
namespace NegativeWords
def X (S : NegativeWords F i) (n : ℕ) (t : ℝ) :=
  ((S.trip n).read (S.L n*t)).1/S.L n
end NegativeWords
end Switching.Two
namespace Switching.Physical
open Two
variable {T γ σ R C D x y z r h : ℝ}
namespace Bands
def budget (γ C T : ℝ) : ℕ := ⌈C/T^γ⌉₊
end Bands
end Switching.Physical
namespace Switching.Two.Paper
variable {F M G : Pair} {φ ξ : State → State} {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ} {e₀ e₁ α u : ℝ}
def Lemma22 (F : Pair) (ξ : State → State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℝ, η =o[𝓝[>] (0:ℝ)] (fun B => B ^ (2/5:ℝ)) →
    ∀ᶠ B in 𝓝[>] (0:ℝ), ∀ p : State,
      p.1^2 + p.2.1^2 + p.2.2^2 ≤ ((1-ε)*B)^2 →
      ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧ t+u+v ≤ C*B^(1/5:ℝ) ∧
        Physical.Path F [(true,t),(false,u),(true,v)] (ξ (0,η B,-B)) p
end Switching.Two.Paper
namespace Switching.Physical
open Two
variable {ι : Type} [DecidableEq ι] {V : ι → State → State} {γ R C x T S : ℝ}
def successful (V : ι → State → State) (T : ℝ) : Set ℕ :=
  {N | (0:State) ∈ interior (reach V T N)}
def minBudget (V : ι → State → State) (T : ℝ) : WithTop ℕ :=
  sInf ((fun N : ℕ => (N : WithTop ℕ)) '' successful V T)
def allowed (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) : Set State :=
  WithTop.recTopCoe (all V T) (reach V T) m
def realRadius (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) :=
  inradius (allowed V T m)
def ballRadius (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' radii (allowed V T m))
end Switching.Physical
namespace Switching.Physical
open Two
variable {ι : Type} [DecidableEq ι] {γ R C x T S : ℝ} {p P : ℕ}
def scaledBudget (γ T : ℝ) (m : WithTop ℕ) : ℝ≥0∞ :=
  WithTop.recTopCoe ∞ (fun i : ℕ => ENNReal.ofReal ((i:ℝ)*T^γ)) m
def limitProfile (R C : ℝ) (p : ℕ) (L : ℝ≥0∞) : ℝ :=
  if L = ∞ then R else radiusProfile R C p L.toReal
end Switching.Physical
namespace Switching.Physical
open Two
variable {ι : Type} [DecidableEq ι] {V : ι → State → State} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}
structure CompleteLaw (V : ι → State → State)
    (γ : ℝ) (P j : ℕ) (R C : ℝ) : Prop where
  original : Law V γ P (j-1) R C
  finite : ∀ T > (0:ℝ), minBudget V T = (minimum V T : WithTop ℕ)
  limit : ∀ n : ℝ → WithTop ℕ, ∀ L : ℝ≥0∞,
    Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 L) →
    Tendsto (fun T => realRadius V T (n T)/T^P) (𝓝[>] 0) (𝓝 (limitProfile R C (j-1) L))
  axis : ∀ n : ℝ → WithTop ℕ, ∀ L : ℝ≥0∞, L < ENNReal.ofReal C →
    Tendsto (fun T => scaledBudget γ T (n T)) (𝓝[>] 0) (𝓝 L) →
    ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ allowed V T (n T)
  radii : ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ m : WithTop ℕ,
    ballRadius V T m = ENNReal.ofReal (realRadius V T m)
  critical : Tendsto (fun T => ((minimum V T-1:ℕ):ℝ)*T^γ) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun T => radius V T (minimum V T)/T^P) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun T => radius V T (minimum V T-1)/T^P) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      (0:State) ∈ interior (reach V T (minimum V T)) ∧ 0 < radius V T (minimum V T) ∧
      (0:State) ∉ interior (reach V T (minimum V T-1)) ∧ radius V T (minimum V T-1) = 0
  power : ∀ᶠ T in 𝓝[>] (0:ℝ), T^(P+1) ≤ R/2*T^P ∧
    euclidean (T^(P+1)) ⊆ reach V T (Bands.budget γ (2*C) T)
end Switching.Physical
namespace Switching.Low
abbrev Fields (ι E : Type) := ι → E → E
variable {ι E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {V : Fields ι E} {a b c : E} {f : E → E} {i : ι} {t T S : ℝ} {k m : ℕ}
def Regular (V : Fields ι E) : Prop := ∀ i, AnalyticAt ℝ (V i) 0
structure Arc (f : E → E) (a b : E) where
  h : ℝ
  pos : 0 < h
  g : ℝ → E
  start : g 0 = a
  finish : g h = b
  ode : ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t
inductive Trip (V : Fields ι E) : E → E → Type where
  | nil (a : E) : Trip V a a
  | cons {a b c : E} (i : ι) (s : Arc (V i) a b) (w : Trip V b c) : Trip V a c
def Trip.len : {a b : E} → Trip V a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ w => w.len + 1
def Trip.time : {a b : E} → Trip V a b → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons _ s w => s.h + w.time
def reachable (V : Fields ι E) (T : ℝ) (k : ℕ) : Set E :=
  {b | ∃ w : Trip V 0 b, 0 < w.len ∧ w.len ≤ k ∧ w.time < T}
def all (V : Fields ι E) (T : ℝ) : Set E :=
  {b | ∃ w : Trip V 0 b, 0 < w.len ∧ w.time < T}
def STLC (V : Fields ι E) : Prop := ∀ T, 0 < T → (0 : E) ∈ interior (all V T)
end Switching.Low
namespace Switching.Low
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ}
def Segment (f : E → E) (h : ℝ) (a b : E) : Prop :=
  0 < h ∧ ∃ g : ℝ → E, g 0 = a ∧ g h = b ∧
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t
def Path (V : Fields ι E) : List (ι × ℝ) → E → E → Prop
  | [], a, b => a = b
  | (i,t) :: u, a, b => ∃ c, Segment (V i) t a c ∧ Path V u c b
end Switching.Low
namespace Switching.Low
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Fields ι E} {h t T : ℝ} {N k : ℕ} {w : List (ι × ℝ)} [DecidableEq ι]
def reach (V : Fields ι E) (T : ℝ) (N : ℕ) : Set E :=
  {q | ∃ w, w ≠ [] ∧ Physical.changes w ≤ N ∧ Physical.duration w < T ∧ Path V w 0 q}
end Switching.Low
namespace Switching.Low
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Fields ι E} {h t T : ℝ}
def Punctured (V : Fields ι E) : Prop :=
  ∀ T > (0:ℝ), insert (0:E) (all V T) ∈ 𝓝 0
end Switching.Low
namespace Switching.Low
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Fields ι E}
def germs (V : Fields ι E) : ι → Germ (𝓝 (0:E)) E := fun i => (V i : Germ _ E)
end Switching.Low
namespace Switching.Two.Reduction
variable {u v t L : ℝ}
open Physical
abbrev Table := List (ℝ × ℝ)
def prepend (u t : ℝ) : Table → Table
  | [] => [(u,t)]
  | (v,h)::w => if u = v then (u,t+h)::w else (u,t)::(v,h)::w
def pack : Table → Table
  | [] => []
  | (u,t)::w => prepend u t (pack w)
def live : Table → ℕ
  | [] => 0
  | (u,_)::w => live w + liveCharge u
def q (w : Table) := live (pack w)
end Switching.Two.Reduction
namespace Switching.Two.Paper
variable {F M G : Pair} {k n j q : ℕ} {i : Kind} {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ} {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
open NegativeWords
/-- A bound on the prescribed physical budget. No convergence of that
budget is required, and all conditions may hold only eventually. -/
def FiniteScale (S : NegativeWords G i) (k : ℕ) (N : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (S.trip n).len ≤ N n+1 ∧ S.L n ≤ T n ∧
    (N n:ℝ)*(T n)^(gamma k i) ≤ C
end Switching.Two.Paper
namespace Switching.Two.Paper
variable {F M G : Pair} {ψ X f : ℝ → ℝ} {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ} {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ} {e₀ e₁ α u : ℝ} {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
open NegativeWords
def Moments41 (G : Pair) (k : ℕ) (ν : ℝ) : Prop :=
  ∀ (i : Kind) (S : NegativeWords G i), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ Q : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Q s-Q t| ≤ ν*|s-t|) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X (σ n) t|^p)
      atTop (𝓝 (∫ t in (0:ℝ)..1, Q t^p))) ∧
    let A := ∫ t in (0:ℝ)..1, Q t^i.α
    let B := ∫ t in (0:ℝ)..1, Q t^(2*k)
    B ≤ Bstar ν k ∧ B ≤ Bstar ν k*(A/Astar ν i)^i.j ∧
    (∀ N T, FiniteScale (S.sub hσ) k N T → 0 < B)
def Local42 (G : Pair) (k : ℕ) (c ν ν₁ β : ℝ) : Prop :=
  ∀ (i : Kind) (S : NegativeWords G i),
    (∃ E, S.ScalarEnergy β E) ∧
    ∀ (E : ℕ → ℝ) (A : ℝ), S.ScalarEnergy β E →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^i.α) atTop (𝓝 A) →
      (∃ B : ℝ, ∀ᶠ n in atTop, S.countScale k n ≤ B) →
      price c ν ν₁ β i*A^i.j ≤
        liminf (fun n => ((S.trip n).liveCount:ℝ)^i.power*E n/(S.L n)^(i.j+2)) atTop
open Affine.Flow
end Switching.Two.Paper
namespace Switching.Two.Reduction
open Physical
variable {F : Pair} {i : Kind} {k : ℕ} {S U : NegativeWords F i} {N : ℕ → ℕ} {T E : ℕ → ℝ}
def BoundedChanges (S : NegativeWords F i) (k : ℕ) (N : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop, changes (S.trip n).schedule ≤ N n ∧ S.L n ≤ T n ∧
    (N n:ℝ)*(T n)^(gamma k i) ≤ H
def effectiveCost (S : NegativeWords F i) (E : ℕ → ℝ) (n : ℕ) :=
  (q (S.trip n).schedule:ℝ)^i.power*E n/(S.L n)^(i.j+2)
end Switching.Two.Reduction
namespace Switching.Two.Reduction
open Physical
variable {F : Pair} {i : Kind} {k : ℕ} {S U : NegativeWords F i} {N : ℕ → ℕ} {T E : ℕ → ℝ} {β a ν : ℝ}
open Paper
variable {c ν₁ : ℝ}
def AnyCuts (F : Pair) (k : ℕ) (c ν ν₁ β : ℝ) : Prop :=
  ∀ (i : Kind) (S : NegativeWords F i),
    (∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ Q : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Q s-Q t| ≤ ν*|s-t|) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X (σ n) t|^p)
        atTop (𝓝 (∫ t in (0:ℝ)..1, Q t^p))) ∧
      let A := ∫ t in (0:ℝ)..1, Q t^i.α
      let B := ∫ t in (0:ℝ)..1, Q t^(2*k)
      B ≤ Bstar ν k ∧ B ≤ Bstar ν k*(A/Astar ν i)^i.j ∧
      (∀ N T, BoundedChanges (S.sub hσ) k N T → 0 < B)) ∧
    (∃ E, S.ScalarEnergy β E) ∧
    ∀ N T E a, BoundedChanges S k N T → S.ScalarEnergy β E →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^i.α) atTop (𝓝 a) →
      price c ν ν₁ β i*a^i.j ≤ liminf (effectiveCost S E) atTop
end Switching.Two.Reduction
namespace Switching.Two.Reduction
open Physical Paper
variable {F M : Pair} {i : Kind} {k : ℕ} {c ν ν₁ β d : ℝ} {ι : Type} {V : ι → State → State}
def Reads [DecidableEq ι] (B : Coding V F i.allows) (G : Pair) (k : ℕ) : Prop :=
  ∀ (T z : ℕ → ℝ) (w : ℕ → List (ι × ℝ)), Tendsto T atTop (𝓝[>] 0) →
    (∀ᶠ n in atTop, z n < 0 ∧ Path V (w n) 0 (0,0,z n) ∧ Physical.duration (w n) < T n) →
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ S : NegativeWords G i,
      (∀ n, S.z n = z (n+d) ∧ (S.trip n).labels = (B.convertWord (w (n+d))).map Prod.fst ∧
        changes (S.trip n).schedule = changes (w (n+d)) ∧
        q (S.trip n).schedule = q (B.convertWord (w (n+d))) ∧
        0 < S.L n ∧ S.L n ≤ T (n+d) ∧
        |2*S.L n-Physical.duration (w (n+d))| ≤ K*(Physical.duration (w (n+d)))^2) ∧
      (∀ (N : ℕ → ℕ) (M : ℝ), 0 < M →
        (∀ᶠ n in atTop, changes (w n) ≤ N n ∧ (N n:ℝ)*(T n)^(gamma k i) ≤ M) →
        BoundedChanges S k (fun n => N (n+d)) (fun n => T (n+d)))
end Switching.Two.Reduction
namespace Switching.Two.Reduction
open Physical Paper
variable {F M : Pair} {i : Kind} {k : ℕ} {c ν ν₁ β d : ℝ}
def FromPhysical (F G : Pair) (k : ℕ) (c ν ν₁ β : ℝ) : Prop :=
  Reads (i := .ends) (discrete F) G k ∧
  Reads (i := .interval) (interval F) G k ∧
  AnyCuts G k c ν ν₁ β
end Switching.Two.Reduction
namespace Switching.Two.Reduction
open Physical Paper
variable {F G M : Pair} {c ν ν₁ β d : ℝ}
def EffectiveCoarse (G : Pair) (β : ℝ) (i : Kind) : Prop :=
  ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip (shadow G) i.allows 0 b),
    b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
    0 < q w.schedule ∧ i.m*(q w.schedule:ℝ) ≤ (changes w.schedule:ℝ)+i.m ∧
      c₀*r^(i.j+2)/(q w.schedule:ℝ)^i.power ≤ β*w.energy
end Switching.Two.Reduction
open Switching
namespace MCSSClaims
theorem thm_1_1_simple_theorem11 : Two.Theorem11 Two.Affine.fields ∧ Two.Theorem11 Two.Quadratic.fields := by sorry
theorem thm_1_1_theorem11 : Two.Theorem11 Two.Affine.fields ∧ Two.Theorem11 Two.Quadratic.fields := by sorry
theorem thm_1_2_affine_complete : Physical.CompleteLaw Two.Affine.fields 2 9 3 (123196597 / 11287019520) ((105815808 / 3079914925) ^ ((1 : ℝ) / 2))
  ∧ Physical.CompleteLaw (Physical.blend Two.Affine.fields) (1 / 2) 9 5 (123196597 / 11287019520) ((1170450000 / 295795029397) ^ ((1 : ℝ) / 4)) := by sorry
theorem thm_1_2_quadratic_complete : Physical.CompleteLaw Two.Quadratic.fields 2 9 3 (7 / (9 * 2 ^ 29)) (9216 * √35 / 175) ∧ Physical.CompleteLaw
  (Physical.blend Two.Quadratic.fields) (1 / 2) 9 5 (7 / (9 * 2 ^ 29)) (20 * √7 / 49) := by sorry
theorem lem_2_1_affine_coarse : ∀ (i : Two.Kind), Two.Reduction.EffectiveCoarse (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) (3 /
  2) i := by sorry
theorem lem_2_1_quadratic_coarse : ∀ (i : Two.Kind), Two.Reduction.EffectiveCoarse (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 1 i := by sorry
theorem lem_2_2_affine_close : Two.Paper.Lemma22 Two.Affine.fields Two.Affine.Flow.back := by sorry
theorem lem_2_2_quadratic_close : Two.Paper.Lemma22 Two.Quadratic.fields Two.Paper.Quad.shift.back := by sorry
theorem lem_4_1_affine_moments : Two.Paper.Moments41 (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (2 / 3) ∧ Two.Paper.Local42
  (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (3 / 2) (2 / 3) (-17 / 3) (3 / 2) := by sorry
theorem lem_4_1_quadratic_moments : Two.Paper.Moments41 (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 (1 / 2) ∧ Two.Paper.Local42
  (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 1 (1 / 2) (1 / 8) 1 := by sorry
theorem lem_4_1_affine : Two.Reduction.FromPhysical Two.Affine.fields (Two.Paper.centered Two.Affine.Flow.modes Two.Affine.Flow.ψ) 4 (3 / 2) (2 /
  3) (-17 / 3) (3 / 2) := by sorry
theorem lem_4_1_quadratic : Two.Reduction.FromPhysical Two.Quadratic.fields (Two.Paper.centered Two.Paper.Quad.modes Two.Quadratic.S) 4 1 (1 / 2)
  (1 / 8) 1 := by sorry
theorem lem_4_2_of_budget : ∀ {G : Two.Pair} {k : ℕ} {i : Two.Kind} {c ν ν₁ β a : ℝ} {S : Two.NegativeWords G i} {N : ℕ → ℕ} {T E : ℕ → ℝ},
  Two.Paper.Local42 G k c ν ν₁ β → 4 ≤ k → Two.Paper.FiniteScale S k N T → S.ScalarEnergy β E → Filter.Tendsto (fun n => ∫ (t : ℝ) in 0..1, |S.X n
  t| ^ i.α) Filter.atTop (nhds a) → Two.Paper.price c ν ν₁ β i * a ^ i.j ≤ Filter.liminf (S.cost E) Filter.atTop := by sorry
theorem lem_4_2_from_low : ∀ {F M : Two.Pair} {φ ξ : State → State} {ω : State → ℝ} {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {i : Two.Kind} {c ν ν₁ β
  d a B : ℝ}, Two.Paper.Normal F M φ ξ ω g H → Two.Paper.Data g H ψ k c ν ν₁ β d → ∀ (J₀ : Two.Shape (Two.Paper.centered M ψ) k) {S :
  Two.NegativeWords (Two.Paper.centered M ψ) i} {E₀ : ℕ → ℝ}, Filter.Tendsto (fun n => ∫ (t : ℝ) in 0..1, |S.X n t| ^ i.α) Filter.atTop (nhds a) →
  (∀ᶠ (n : ℕ) in Filter.atTop, S.countScale k n ≤ B) → S.ScalarEnergy β E₀ → Two.Paper.price c ν ν₁ β i * a ^ i.j ≤ Filter.liminf (S.cost E₀)
  Filter.atTop := by sorry
theorem lem_4_2_any_cuts : ∀ {F : Two.Pair} {k : ℕ} {β ν c ν₁ : ℝ} (J : Two.Shape F k), Two.Paper.Moments41 F k ν ∧ Two.Paper.Local42 F k c ν ν₁ β
  → Two.Reduction.AnyCuts F k c ν ν₁ β := by sorry
theorem cor_6_1_family_complete : ∀ (k : ℕ), 4 ≤ k → Physical.CompleteLaw (Two.Family.fields k) (↑k - 2) (2 * k + 1) 3 (Two.Family.radiusConstant
  k) (Two.Family.switchConstant k Two.Kind.ends (1 / 12)) ∧ Physical.CompleteLaw (Physical.blend (Two.Family.fields k)) ((↑k - 3) / 2) (2 * k + 1)
  5 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.interval (1 / 2880)) := by sorry
theorem cor_6_1_family : ∀ (k : ℕ), 4 ≤ k → Two.Reduction.FromPhysical (Two.Family.fields k) (Two.Paper.centered (Two.Family.fields k)
  Two.Paper.Poly.ψ) k 1 (1 / 2) (1 / 2) 1 := by sorry
theorem cor_6_1_arbitrarily_high : ∀ (x : ℝ), ∃ k : ℕ, 4 ≤ k ∧ x < ↑k - 2 ∧ x < (↑k - 3) / 2 ∧ Physical.CompleteLaw (Two.Family.fields k) (↑k - 2)
  (2 * k + 1) 3 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.ends (1 / 12)) ∧ Physical.CompleteLaw (Physical.blend
  (Two.Family.fields k)) ((↑k - 3) / 2) (2 * k + 1) 5 (Two.Family.radiusConstant k) (Two.Family.switchConstant k Two.Kind.interval (1 / 2880)) := by sorry
theorem prop_C_1_proposition_C1 : ∀ {ι : Type} [inst : Fintype ι] {E : Type} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → (∀ (T :
  ℝ), 0 < T → 0 ∈ interior (Low.all F T)) → ∀ (T : ℝ), 0 < T → 0 ∈ interior (Low.reachable F T (max 5 (Fintype.card ι))) := by sorry
theorem prop_C_1_C1_lists : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : Fintype ι] [FiniteDimensional ℝ E]
  [inst_4 : DecidableEq ι], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → (∀ T > 0,
  0 ∈ interior (⋃ N, Low.reach F T N)) → ∀ T > 0, ∃ r > 0, ∀ x ∈ Metric.ball 0 r, ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧
  Physical.changes w ≤ max 5 (Fintype.card ι) - 1 ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path F w 0 x := by sorry
theorem prop_C_1_C1_return : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {T : ℝ} [inst_2 : Fintype ι]
  [FiniteDimensional ℝ E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → ∀ (F : Low.Fields ι E), (∀ (i : ι), AnalyticAt ℝ (F i) 0) → Low.STLC F
  → 0 < T → ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Fintype.card ι) ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path F w
  0 0 := by sorry
theorem prop_C_1_C1_germ_lists : ∀ {ι E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {V : Low.Fields ι E} {T : ℝ} [Finite ι]
  [inst_3 : DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E], Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 → Low.Regular V → Low.Punctured
  V → 0 < T → ∃ r > 0, ∀ x ∈ Metric.ball 0 r, ∃ w, w ≠ [] ∧ w.length ≤ max 5 (Set.range (Low.germs V)).ncard ∧ Physical.changes w ≤ max 5
  (Set.range (Low.germs V)).ncard - 1 ∧ (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧ Physical.duration w < T ∧ Low.Path V w 0 x := by sorry
end MCSSClaims
