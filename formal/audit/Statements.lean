import Full

/-! Read-only checks of the public statements against the formulas in main.pdf.
No declaration from this file is imported by the development. The expression
guards compare definitions, and the type ascriptions check theorem statements
in the elaborated environment. The proof terms are checked separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Switching Switching.Two Switching.Physical Set Filter
open scoped Topology

-- State, Euclidean open ball and the nonnegative set of candidate radii.
#guard_expr State =~ ℝ × ℝ × ℝ
#guard_expr Physical.Weight =~ Set.Icc (0:ℝ) 1
#guard_expr euclidean =~ fun r : ℝ => {q : State | q.1^2+q.2.1^2+q.2.2^2 < r^2}
#guard_expr inradius =~ fun S : Set State =>
  sSup {r : ℝ | r = 0 ∨ (0 < r ∧ euclidean r ⊆ S)}

-- Equations (1.1), (1.2), (6.1) and the interval alphabet.
#guard_expr (fun x y z : ℝ => Affine.fields false (x,y,z)) =~
  fun x y z : ℝ => (-1+87*z,x+(13*y+97*z)/2,-x-y/2+53*z/2)
#guard_expr (fun x y z : ℝ => Affine.fields true (x,y,z)) =~
  fun x y z : ℝ => (1-87*z,x-(5*y+81*z)/2,x+y/2-49*z/2)
#guard_expr (fun x y z : ℝ => Quadratic.fields false (x,y,z)) =~
  fun x _ _ : ℝ => ((-1:ℝ),(0:ℝ),-3*x^2)
#guard_expr (fun x y z : ℝ => Quadratic.fields true (x,y,z)) =~
  fun x y z : ℝ => ((1:ℝ),x+(x+y/2)^2,3*x^2+2*x*y+y^2+(x+y)*z-z^2/4)
#guard_expr (fun (k : ℕ) (x y z : ℝ) => Family.fields k false (x,y,z)) =~
  fun (_ : ℕ) (_ _ _ : ℝ) => ((-1:ℝ),(0:ℝ),(0:ℝ))
#guard_expr (fun (k : ℕ) (x y z : ℝ) => Family.fields k true (x,y,z)) =~
  fun (k : ℕ) (x y _ : ℝ) => ((1:ℝ),x+x^2,(y-x^2)^2-x^(2*k))
#guard_expr Physical.blend =~
  fun (F : Bool → State → State) (p : Set.Icc (0:ℝ) 1) (x : State) =>
    (1-p.val) • F false x + p.val • F true x

-- Positive flow segments solve the real differential equation including
-- one-sided derivatives at both endpoints.
#guard_expr Physical.Segment =~ fun (f : State → State) (h : ℝ) (x y : State) =>
  0 < h ∧ ∃ g : ℝ → State, g 0 = x ∧ g h = y ∧
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t

section
variable {ι : Type} (V : ι → State → State) (w : List (ι × ℝ)) (i j : ι)
  (a b : State) (t s T : ℝ) (N : ℕ)

#guard_expr Physical.duration ([] : List (ι × ℝ)) =~ (0:ℝ)
#guard_expr Physical.duration ((i,t)::w) =~ t+Physical.duration w
#guard_expr Physical.Path V [] a b =~ (a = b)
#guard_expr Physical.Path V ((i,t)::w) a b =~
  ∃ c, Physical.Segment (V i) t a c ∧ Physical.Path V w c b
#guard_expr Physical.segments V T N =~
  {b | ∃ p : List (ι × ℝ), p ≠ [] ∧ p.length ≤ N+1 ∧
     Physical.duration p < T ∧ Physical.Path V p 0 b}
#guard_expr Physical.all V T =~ ⋃ n : ℕ, Physical.segments V T n
#guard_expr Physical.controllable V =~
  ∀ t : ℝ, 0 < t → (0:State) ∈ interior (⋃ n : ℕ, Physical.segments V t n)
#guard_expr Physical.uniform V =~
  ∃ n : ℕ, ∀ t : ℝ, 0 < t → (0:State) ∈ interior (Physical.segments V t n)

variable [DecidableEq ι]
#guard_expr changes ([] : List (ι × ℝ)) =~ (0:ℕ)
#guard_expr changes [(i,t)] =~ (0:ℕ)
#guard_expr changes ((i,t)::(j,s)::w) =~ (if i = j then 0 else 1)+changes ((j,s)::w)
#guard_expr Physical.reach V T N =~
  {q | ∃ p : List (ι × ℝ), p ≠ [] ∧ changes p ≤ N ∧
     Physical.duration p < T ∧ Physical.Path V p 0 q}
#guard_expr Physical.minimum V T =~
  sInf {n : ℕ | (0:State) ∈ interior (Physical.reach V T n)}
#guard_expr Physical.radius V T N =~ inradius (Physical.reach V T N)
#guard_expr Physical.fullRadius V T =~ inradius (⋃ n : ℕ, Physical.segments V T n)
end

-- Original two fixed fields, with simultaneous coverage of the whole ball.
#check (Two.Paper.affine_law.1.system.ball :
  ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧
    {q : State | q.1^2+q.2.1^2+q.2.2^2 < r^2} ⊆
    {q | ∃ w : List (Bool × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧
           Physical.duration w < T ∧ Physical.Path Affine.fields w 0 q})
#check (Two.Paper.affine_law.1.system.missed :
  ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ → ∀ z : ℝ, z < 0 →
    ¬ ∃ w : List (Bool × ℝ), w ≠ [] ∧ changes w ≤ N ∧
         Physical.duration w < T ∧ Physical.Path Affine.fields w 0 (0,0,z))
#check (Two.Paper.affine_law.1.system.count :
  ∀ T N, Physical.reach Affine.fields T N = Physical.segments Affine.fields T N)

-- The same assertions for piecewise constant real weights in the closed unit interval.
#check (Two.Paper.affine_law.2.system.ball :
  ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧
    {q : State | q.1^2+q.2.1^2+q.2.2^2 < r^2} ⊆
    {q | ∃ w : List (Set.Icc (0:ℝ) 1 × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧
           Physical.duration w < T ∧ Physical.Path (blend Affine.fields) w 0 q})
#check (Two.Paper.affine_law.2.system.missed :
  ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ → ∀ z : ℝ, z < 0 →
    ¬ ∃ w : List (Set.Icc (0:ℝ) 1 × ℝ), w ≠ [] ∧ changes w ≤ N ∧
         Physical.duration w < T ∧ Physical.Path (blend Affine.fields) w 0 (0,0,z))
#check (Two.Paper.affine_law.2.system.count :
  ∀ T N, Physical.reach (blend Affine.fields) T N = Physical.segments (blend Affine.fields) T N)

-- The exact constants in Theorem 1.2 and Corollary 6.1.
#check (Two.Paper.simple_theorem11 : Theorem11 Affine.fields ∧ Theorem11 Quadratic.fields)
#check (Two.Paper.affine_law :
  Physical.Law Affine.fields 2 9 2 (123196597/11287019520)
    ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
  Physical.Law (blend Affine.fields) (1/2) 9 4 (123196597/11287019520)
    ((1170450000/295795029397:ℝ)^((1:ℝ)/4)))
#check (Two.Paper.quadratic_law :
  Physical.Law Quadratic.fields 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
  Physical.Law (blend Quadratic.fields) (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49))
#check (Two.Paper.family_law : ∀ k : ℕ, 4 ≤ k →
  Physical.Law (Family.fields k) ((k:ℝ)-2) (2*k+1) 2
    (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
  Physical.Law (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 4
    (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)))
#guard_expr Family.radiusConstant =~
  fun k : ℕ => (1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)/2^(2*k+1)
#guard_expr Family.switchConstant =~ fun (k : ℕ) (i : Kind) (K : ℝ) =>
  i.m*2^(gamma k i)*(K*((1/4:ℝ)^i.α/(1+i.α))^i.j/
    ((1/4:ℝ)^(2*k)/(2*(k:ℝ)+1)))^((i.power:ℝ)⁻¹)
#guard_expr Kind.ends.j =~ (3:ℕ)
#guard_expr Kind.interval.j =~ (5:ℕ)
#guard_expr Kind.ends.m =~ (2:ℝ)
#guard_expr Kind.interval.m =~ (1:ℝ)
#guard_expr Kind.ends.power =~ (2:ℕ)
#guard_expr Kind.interval.power =~ (4:ℕ)
#guard_expr Kind.α =~ fun i : Kind => 2/(i.j:ℝ)
#check (Two.gamma_ends : ∀ {k : ℕ}, 4 ≤ k → Two.gamma k .ends = (k:ℝ)-2)
#check (Two.gamma_pc : ∀ {k : ℕ}, 4 ≤ k → Two.gamma k .interval = ((k:ℝ)-3)/2)

-- Unpack all quantifiers of the law once, for an arbitrary system.
#guard_expr Two.radiusProfile =~ fun (R C : ℝ) (p : ℕ) (x : ℝ) =>
  if x ≤ 0 then 0 else R * max 0 (1-(C/x)^p)

section
variable {ι : Type} {V : ι → State → State} [DecidableEq ι]
  {γ R C : ℝ} {P p : ℕ} (h : Physical.Law V γ P p R C)
#check (h.system.analytic : ∀ j a, AnalyticAt ℝ (V j) a)
#check (h.system.unique : ∀ {w a b c}, Physical.Path V w a b → Physical.Path V w a c → b = c)
#check (h.system.ball : ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∃ r : ℝ,
  0 < r ∧ euclidean r ⊆ Physical.segments V T N)
#check (h.system.missed : ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
  ∀ z : ℝ, z < 0 → (0,0,z) ∉ Physical.reach V T N)
#check (h.system.stlc : Physical.controllable V)
#check (h.system.negative : ¬ Physical.uniform V)
#check (h.constants : 0 < R ∧ 0 < C)
#check (h.exact : ∀ T, 0 < T → ∀ N, (0:State) ∈ interior (Physical.reach V T N) ↔
  Physical.minimum V T ≤ N)
#check (h.switches : Tendsto (fun T : ℝ => (Physical.minimum V T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C))
#check (h.ratio : Tendsto (fun T : ℝ => (Physical.minimum V T:ℝ)/(C*T^(-γ))) (𝓝[>] 0) (𝓝 1))
#check (h.miss : ∀ x : ℝ, x < C → ∀ n : ℝ → ℕ,
  Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
    ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ Physical.reach V T (n T))
#check (h.balls : ∀ᶠ T in 𝓝[>] 0, euclidean (Physical.fullRadius V T) ⊆ Physical.all V T ∧
  ∀ N, euclidean (Physical.radius V T N) ⊆ Physical.segments V T N ∧
    (0 < Physical.radius V T N ↔ Physical.minimum V T ≤ N))
#check (h.recovery : ∀ x y r : ℝ, C < x → x < y → 0 < r → r < radiusProfile R C p x →
  ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^γ → euclidean (r*T^P) ⊆ Physical.segments V T N)
#check (h.finite : ∀ x : ℝ, ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
  Tendsto (fun T => Physical.radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 (radiusProfile R C p x)))
#check (h.infinite : ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) atTop →
  Tendsto (fun T => Physical.radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 R))
#check (h.unrestricted : Tendsto (fun T => Physical.fullRadius V T/T^P) (𝓝[>] 0) (𝓝 R))
#check (h.uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
  |Physical.radius V T N/T^P-radiusProfile R C p ((N:ℝ)*T^γ)| < ε)
end

-- Orders and the two encoded alphabets.
#guard_expr Two.End =~ fun u : ℝ => u = -1 ∨ u = 1
#guard_expr Two.PC =~ fun u : ℝ => -1 ≤ u ∧ u ≤ 1
#guard_expr Two.Theorem11 =~ fun F : Pair =>
  Counterexamples F ∧ OrderLaw F End 2 9 ∧ OrderLaw F PC (1/2) 9
#guard_expr Two.OrderLaw =~ fun (F : Pair) (C : Alphabet) (g : ℝ) (P : ℕ) =>
  ∃ l L c D : ℝ, 0 < l ∧ 0 < L ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ T in 𝓝[>] 0,
    (Two.minimum F C T:ℝ)*T^g ∈ Icc l L ∧
    Two.fullRadius F C T ∈ Icc (c*T^P) (D*T^P) ∧
    (∃ N : ℕ, (N:ℝ)*T^g ≤ L ∧ euclidean (c*T^P) ⊆ Two.reach F C T N) ∧
    ∀ N : ℕ, (N:ℝ)*T^g < l → ∀ z : ℝ, z < 0 → (0,0,z) ∉ Two.reach F C T N

-- Appendix A, including the exact open time cutoff and the distinction at N = 1.
#guard_expr Mode =~ Bool × Bool
#guard_expr Switching.field =~ fun (m : Bool × Bool) (q : State) =>
  ((if m.1 then (1:ℝ) else -1),(if m.2 then (1:ℝ) else -1),12*q.1^2 - 80*q.2.1^4)
#guard_expr Four.D =~ fun n : ℕ =>
  if Even n then 1+(((n:ℝ)-1)^2-1)/Real.sqrt (((n:ℝ)-1)^2+1) else (n:ℝ)
#guard_expr Four.profile =~ fun x : ℝ => 1-((max 1 x)⁻¹)^2
#guard_expr Four.depth =~ fun (N : ℕ) (T : ℝ) => T^5-T^3/(Four.D N)^2
#check (Four.Groups.physical_iff : ∀ N : ℕ, ∀ T : ℝ,
  (0:State) ∈ interior (Physical.reach field T N) ↔ 2 ≤ N ∧ 1/Four.D N < T)
#check (Physical.four_least : ∀ {T : ℝ}, 0 < T →
  IsLeast {N : ℕ | 2 ≤ N ∧ 1/T < Four.D N} (Physical.minimum field T))
#check (Four.single : ∀ {T : ℝ}, 0 < T →
  ((∃ z : ℝ, z < 0 ∧ (0,0,z) ∈ Physical.reach field T 1) ↔ 1 < T) ∧
  (0:State) ∉ interior (Physical.reach field T 1))
#check (Physical.four_asymptotics :
   Tendsto (fun T : ℝ => (Physical.minimum field T:ℝ)*T) (𝓝[>] 0) (𝓝 1) ∧
   (∀ n : ℝ → ℕ, ∀ x : ℝ, Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) (𝓝 x) →
     Tendsto (fun T => Physical.radius field T (n T)/T^5) (𝓝[>] 0) (𝓝 (Four.profile x))) ∧
   (∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T) (𝓝[>] 0) atTop →
     Tendsto (fun T => Physical.radius field T (n T)/T^5) (𝓝[>] 0) (𝓝 1)) ∧
   Tendsto (fun T => Physical.fullRadius field T/T^5) (𝓝[>] 0) (𝓝 1))
#check (Four.negative_iff : ∀ {z T : ℝ} {N : ℕ}, 0 < T → z < 0 →
  ((0,0,z) ∈ Physical.reach field T N ↔ 1 ≤ N ∧ -z < T^5-T^3/(Four.D N)^2))
#check (Four.effective_ball : ∀ {T : ℝ}, 0 < T → T ≤ 1/512 → ∀ N : ℕ,
  euclidean (max 0 (Four.profile (N*T)-210*T^((2:ℝ)/3)-510*T)*T^5) ⊆
    Physical.segments field T N)
#check (Four.effective_radius : ∀ {T : ℝ}, 0 < T → T ≤ 1/512 → ∀ N : ℕ,
  0 ≤ Four.profile (N*T)-Four.radius T N/T^5 ∧
  Four.profile (N*T)-Four.radius T N/T^5 ≤ 210*T^((2:ℝ)/3)+510*T ∧
  210*T^((2:ℝ)/3)+510*T ≤ 274*T^((2:ℝ)/3))

-- The matrix samples on the reproduction page use real positive durations.
open Switching.Certificate
#check (Sample.endpoints : ∀ (q : State) (T : ℝ) (N : ℕ),
  q ∈ Physical.reach Affine.fields T N ↔
    ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ Sample.time w < T ∧
      (∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 ∧ e.1*e.2 = 0) ∧
      Sample.state (Sample.start w) = q)
#check (Sample.mixtures : ∀ (q : State) (T : ℝ) (N : ℕ),
  q ∈ Physical.reach (blend Affine.fields) T N ↔
    ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ Sample.time w < T ∧
      (∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2) ∧
      Sample.state (Sample.start w) = q)
#guard_expr Certificate.rowTest =~
  fun (F : State → State) (M : Certificate.Op) (p : State) (r : ℝ) =>
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 =>
      |Certificate.row i (M (F p))| / r + ∑ j : Fin 3,
        sSup ((fun t => |Certificate.row i
          ((ContinuousLinearMap.id ℝ State - M.comp (fderiv ℝ F t)) (Certificate.axis j))|)
          '' Metric.closedBall p r)
#check Certificate.Check.criterion
#check Certificate.Check.regular
#check Certificate.Check.solve
#check Certificate.Dyadic.Word580.closing
#check Certificate.Dyadic.Word580.physical
#check Certificate.Dyadic.Word32.closing
#check Certificate.Dyadic.Word32.physical
