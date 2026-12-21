import MCSS19

/-! Independently elaborated acceptance checks. The earlier Statements.lean
is also checked, unchanged. None of the audited modules imports this file. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Switching Switching.Two Switching.Physical Set Filter
open scoped Topology ENNReal

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : ι → E → E) (f : E → E) (a b : E) (T h : ℝ) (w : List (ι × ℝ)) (i : ι) (N : ℕ)

#guard_expr Low.Regular F =~ (∀ j, AnalyticAt ℝ (F j) 0)
#guard_expr Low.Segment f h a b =~
  (0 < h ∧ ∃ g : ℝ → E, g 0 = a ∧ g h = b ∧
    ∀ s ∈ Icc 0 h, HasDerivWithinAt g (f (g s)) (Icc 0 h) s)
#guard_expr Low.Path F [] a b =~ (a = b)
#guard_expr Low.Path F ((i,h)::w) a b =~
  (∃ c, Low.Segment (F i) h a c ∧ Low.Path F w c b)
#guard_expr Low.all F T =~ {b | ∃ u : Low.Trip F 0 b, 0 < u.len ∧ u.time < T}
#guard_expr Low.reachable F T N =~
  {b | ∃ u : Low.Trip F 0 b, 0 < u.len ∧ u.len ≤ N ∧ u.time < T}
#guard_expr Low.STLC F =~ (∀ t > (0:ℝ), (0:E) ∈ interior (Low.all F t))
#guard_expr Low.Covers F N =~ (∀ t > (0:ℝ), (0:E) ∈ interior (Low.reachable F t N))
#check (Low.list_iff (V := F) (T := T) (k := N) :
  Low.reachable F T N =
    {x | ∃ v, v ≠ [] ∧ v.length ≤ N ∧ Physical.duration v < T ∧ Low.Path F v 0 x})
#check (Low.exact_pieces (V := F) (T := T) (N := N) :
  Low.reachable F T (N+1) = {x | ∃ v, v.length = N+1 ∧ Physical.duration v < T ∧ Low.Path F v 0 x})
variable [DecidableEq ι]
#guard_expr Low.reach F T N =~
  {x | ∃ v, v ≠ [] ∧ changes v ≤ N ∧ Physical.duration v < T ∧ Low.Path F v 0 x}
#guard_expr Low.Uniform F =~ (∃ n : ℕ, ∀ t > (0:ℝ), (0:E) ∈ interior (Low.reach F t n))
#check (Low.reach_eq (V := F) (T := T) (N := N) :
  Low.reach F T N = Low.reachable F T (N+1))
#check (Low.all_reach (V := F) (T := T) : Low.all F T = ⋃ n : ℕ, Low.reach F T n)

variable [FiniteDimensional ℝ E] [Fintype ι]
#check (Access.fixed_time_switches (V := F) :
  (∀ i, AnalyticAt ℝ (F i) 0) →
  (∀ t > (0:ℝ), (0:E) ∈ interior (Low.all F t)) →
  ∀ t > (0:ℝ), ∃ n : ℕ, (0:E) ∈ interior (Low.reach F t n))
#check (Low.proposition_C1 (ι := ι) (E := E) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  ∀ V : ι → E → E, (∀ i, AnalyticAt ℝ (V i) 0) →
  (∀ t > (0:ℝ), (0:E) ∈ interior (Low.all V t)) →
  ∀ t > (0:ℝ), (0:E) ∈ interior (Low.reachable V t (max 5 (Fintype.card ι))))
#check (Low.C1_lists (ι := ι) (E := E) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  ∀ V : ι → E → E, (∀ i, AnalyticAt ℝ (V i) 0) →
  (∀ t > (0:ℝ), (0:E) ∈ interior (⋃ n : ℕ, Low.reach V t n)) →
  ∀ t > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:E) r, ∃ v : List (ι × ℝ),
    v ≠ [] ∧ v.length ≤ max 5 (Fintype.card ι) ∧ changes v ≤ max 5 (Fintype.card ι) - 1 ∧
    (∀ p ∈ v, 0 < p.2) ∧ 0 < Physical.duration v ∧ Physical.duration v < t ∧ Low.Path V v 0 x)
#check (Low.C1_return (ι := ι) (E := E) (T := T) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  ∀ V : ι → E → E, (∀ i, AnalyticAt ℝ (V i) 0) → Low.STLC V → 0 < T →
  ∃ v : List (ι × ℝ), v ≠ [] ∧ v.length ≤ max 5 (Fintype.card ι) ∧
    (∀ p ∈ v, 0 < p.2) ∧ 0 < Physical.duration v ∧ Physical.duration v < T ∧ Low.Path V v 0 0)
#check (Low.C1_distinct (V := F) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  Low.Regular F → Low.STLC F → Low.Covers F (max 5 (range F).ncard))
#check (Low.dimension_lower (V := F) :
  Low.Regular F → Low.STLC F → ¬Low.Uniform F → 3 ≤ Module.finrank ℝ E)
end

#check (Low.least_dimension : IsLeast {n | Low.FailsIn n} 3)


section
variable {ι : Type} [DecidableEq ι] (V : ι → State → State)
    (F : Pair) (T γ R C x : ℝ) (m : WithTop ℕ) (p P j N : ℕ)
#guard_expr minBudget V T =~ sInf ((fun n : ℕ => (n : WithTop ℕ)) ''
    {n | (0:State) ∈ interior (Physical.reach V T n)})
#guard_expr allowed V T (N : WithTop ℕ) =~ Physical.reach V T N
#guard_expr allowed V T ⊤ =~ Physical.all V T
#guard_expr ballRadius V T m =~ sSup (ENNReal.ofReal ''
    {r | r = (0:ℝ) ∨ (0 < r ∧ euclidean r ⊆ allowed V T m)})
#guard_expr realRadius V T m =~ inradius (allowed V T m)
#guard_expr scaledBudget γ T (N : WithTop ℕ) =~ ENNReal.ofReal ((N:ℝ)*T^γ)
#guard_expr scaledBudget γ T ⊤ =~ ∞
#check (minBudget_top (V := V) (T := T) :
    minBudget V T = ⊤ ↔ ∀ n, (0:State) ∉ interior (Physical.reach V T n))
#check (minBudget_le (V := V) (T := T) N :
    minBudget V T ≤ (N : WithTop ℕ) ↔ (0:State) ∈ interior (Physical.reach V T N))
#check (minBudget_pc F T : minBudget (blend F) T ≤ minBudget F T)
#check (ballRadius_pc F T m : ballRadius F T m ≤ ballRadius (blend F) T m)
#check (limitProfile_top R C p : limitProfile R C p ∞ = R)
#check (limitProfile_zero R C p : limitProfile R C p 0 = 0)
#check (limitProfile_positive R C p (x := x) : 0 < x →
   limitProfile R C p (ENNReal.ofReal x) = R*max 0 (1-(C/x)^p))
variable (h : CompleteLaw V γ P j R C)
#check (h.finite : ∀ t > (0:ℝ), minBudget V t = (Physical.minimum V t : WithTop ℕ))
#check (h.original.ratio :
    Tendsto (fun t : ℝ => (Physical.minimum V t:ℝ)/(C*t^(-γ))) (𝓝[>] 0) (𝓝 1))
#check (h.limit : ∀ n : ℝ → WithTop ℕ, ∀ L : ℝ≥0∞,
    Tendsto (fun t => scaledBudget γ t (n t)) (𝓝[>] 0) (𝓝 L) →
    Tendsto (fun t => realRadius V t (n t)/t^P) (𝓝[>] 0) (𝓝 (limitProfile R C (j-1) L)))
#check (h.axis : ∀ n : ℝ → WithTop ℕ, ∀ L : ℝ≥0∞, L < ENNReal.ofReal C →
    Tendsto (fun t => scaledBudget γ t (n t)) (𝓝[>] 0) (𝓝 L) →
    ∀ᶠ t in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ allowed V t (n t))
#check (h.radii : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : WithTop ℕ,
    ballRadius V t n = ENNReal.ofReal (realRadius V t n))
#check (h.critical : Tendsto (fun t => ((Physical.minimum V t-1:ℕ):ℝ)*t^γ) (𝓝[>] 0) (𝓝 C) ∧
    Tendsto (fun t => Physical.radius V t (Physical.minimum V t)/t^P) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => Physical.radius V t (Physical.minimum V t-1)/t^P) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (0:State) ∈ interior (Physical.reach V t (Physical.minimum V t)) ∧ 0 < Physical.radius V t (Physical.minimum V t) ∧
      (0:State) ∉ interior (Physical.reach V t (Physical.minimum V t-1)) ∧ Physical.radius V t (Physical.minimum V t-1) = 0)
#check (h.power : ∀ᶠ t in 𝓝[>] (0:ℝ), t^(P+1) ≤ R/2*t^P ∧
    euclidean (t^(P+1)) ⊆ Physical.reach V t (Bands.budget γ (2*C) t))
#guard_expr HalfLaw F =~
  (Tendsto (fun t => (Physical.minimum F (t/2):ℝ)/(Physical.minimum F t:ℝ)) (𝓝[>] 0) (𝓝 4) ∧
   Tendsto (fun t => (Physical.minimum (blend F) (t/2):ℝ)/(Physical.minimum (blend F) t:ℝ))
    (𝓝[>] 0) (𝓝 (Real.sqrt 2)))
#guard_expr Physical.Comparison F =~
  (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 < s → s < t →
    interior (Physical.all (blend F) s) ⊆ Physical.all F t ∧
    fullRadius (blend F) s ≤ fullRadius F t ∧ fullRadius F t ≤ fullRadius (blend F) t)
end

#check (affine_complete :
    CompleteLaw Affine.fields 2 9 3 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    CompleteLaw (blend Affine.fields) (1/2) 9 5 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)))
#check (quadratic_complete :
    CompleteLaw Quadratic.fields 2 9 3 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    CompleteLaw (blend Quadratic.fields) (1/2) 9 5 (7/(9*2^29)) (20*Real.sqrt 7/49))
#check (family_complete : ∀ k : ℕ, 4 ≤ k →
    CompleteLaw (Family.fields k) ((k:ℝ)-2) (2*k+1) 3
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    CompleteLaw (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 5
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)))
#check (four_mixed : ∀ (n : ℝ → WithTop ℕ) (L : ℝ≥0∞),
    Tendsto (fun t => scaledBudget 1 t (n t)) (𝓝[>] 0) (𝓝 L) →
    Tendsto (fun t => realRadius Switching.field t (n t)/t^5) (𝓝[>] 0) (𝓝 (limitProfile 1 1 2 L)))
#check (half_affine : HalfLaw Affine.fields)
#check (half_quadratic : HalfLaw Quadratic.fields)
#check (affine_compare : Physical.Comparison Affine.fields)
#check (quadratic_compare : Physical.Comparison Quadratic.fields)


section
open Two.Paper Two.NegativeWords
variable (F M G : Pair) (ξ : State → State) (ψ : ℝ → ℝ) (i : Kind)
    (k q : ℕ) (β c ν ν₁ d : ℝ) (S : NegativeWords G i) (N : ℕ → ℕ) (T : ℕ → ℝ)

#guard_expr CoarseCost G β i =~
  (∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip (shadow G) i.allows 0 b),
    b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
    0 < w.liveCount ∧ c₀*r^(i.j+2)/(w.liveCount:ℝ)^i.power ≤ β*w.energy)
#check (Two.Paper.affine.coarse : ∀ j, CoarseCost (centered Affine.Flow.modes Affine.Flow.ψ) (3/2) j)
#check (Two.Paper.quadratic.coarse : ∀ j, CoarseCost (centered Quad.modes Quadratic.S) 1 j)
#guard_expr Lemma22 F ξ =~
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ η : ℝ → ℝ, η =o[𝓝[>] (0:ℝ)] (fun B => B ^ (2/5:ℝ)) →
    ∀ᶠ B in 𝓝[>] (0:ℝ), ∀ p : State, p.1^2+p.2.1^2+p.2.2^2 ≤ ((1-ε)*B)^2 →
      ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧ t+u+v ≤ C*B^(1/5:ℝ) ∧
        Physical.Path F [(true,t),(false,u),(true,v)] (ξ (0,η B,-B)) p)
#check (affine_close : Lemma22 Affine.fields Affine.Flow.back)
#check (quadratic_close : Lemma22 Quadratic.fields Quad.shift.back)
#check (family_close : ∀ k : ℕ, 4 ≤ k → Lemma22 (Family.fields k) id)
#guard_expr Blowup.OffCenter F =~
  (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ p : State, p - (0,0,c₂*t^5) ∈ euclidean (c₁*t^5) →
      (∃ a b v : ℝ, 0 < a ∧ 0 < b ∧ 0 < v ∧ a+b+v < t ∧
        Physical.Path F [(true,a),(false,b),(true,v)] 0 p) ∧
      p ∈ Physical.reach F t 2 ∧ p ∈ Physical.reach (blend F) t 2)
#check (Blowup.affine_off_center : Blowup.OffCenter Affine.fields)
#check (Blowup.quadratic_off_center : Blowup.OffCenter Quadratic.fields)
#guard_expr FiniteScale S k N T =~
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (S.trip n).len ≤ N n+1 ∧
    S.L n ≤ T n ∧ (N n:ℝ)*(T n)^(gamma k i) ≤ C)
#guard_expr Moments41 G k ν =~
  (∀ (j : Kind) (W : NegativeWords G j), ∃ ρ : ℕ → ℕ, ∃ hρ : StrictMono ρ, ∃ Q : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧
    (∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Q u-Q t| ≤ ν*|u-t|) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫ t in (0:ℝ)..1, |W.X (ρ n) t|^p)
      atTop (𝓝 (∫ t in (0:ℝ)..1, Q t^p))) ∧
    let a := ∫ t in (0:ℝ)..1, Q t^j.α
    let b := ∫ t in (0:ℝ)..1, Q t^(2*k)
    b ≤ Bstar ν k ∧ b ≤ Bstar ν k*(a/Astar ν j)^j.j ∧
    (∀ n t, FiniteScale (W.sub hρ) k n t → 0 < b))
#guard_expr Local42 G k c ν ν₁ β =~
  (∀ (j : Kind) (W : NegativeWords G j), (∃ e, W.ScalarEnergy β e) ∧
    ∀ (e : ℕ → ℝ) (a : ℝ), W.ScalarEnergy β e →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, |W.X n t|^j.α) atTop (𝓝 a) →
      (∃ B : ℝ, ∀ᶠ n in atTop, ((W.trip n).liveCount:ℝ)*(W.L n)^(gamma k j) ≤ B) →
      price c ν ν₁ β j*a^j.j ≤
        liminf (fun n => ((W.trip n).liveCount:ℝ)^j.power*e n/(W.L n)^(j.j+2)) atTop)
#check (affine_moments :
  Moments41 (centered Affine.Flow.modes Affine.Flow.ψ) 4 (2/3) ∧
  Local42 (centered Affine.Flow.modes Affine.Flow.ψ) 4 (3/2) (2/3) (-17/3) (3/2))
#check (quadratic_moments :
  Moments41 (centered Quad.modes Quadratic.S) 4 (1/2) ∧
  Local42 (centered Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1)
#check (family_moments : ∀ k : ℕ, 4 ≤ k →
  Moments41 (centered (Family.fields k) Poly.ψ) k (1/2) ∧
  Local42 (centered (Family.fields k) Poly.ψ) k 1 (1/2) (1/2) 1)
#guard_expr charge Kind.ends q =~ 2*q+3
#guard_expr charge Kind.interval q =~ q+3
#check affine_joint_axis
#check quadratic_joint_axis
#check family_joint_axis
#check Realization.active_time
#check Reference.fractions
#check SampleLaw.strict_recovery
end


section
open MeasureTheory Access.Kawski
variable (a b T σ : ℝ) (q : Access.Kawski.Four) (x : ℝ → ℝ) (n : ℕ)
#guard_expr Access.Kawski.Four =~ ℝ × ℝ × ℝ × ℝ
#guard_expr Access.Kawski.rhs a q =~ (a,q.1,q.1^3,q.2.2.1^2-q.2.1^7)
#guard_expr Access.Kawski.fields true =~ Access.Kawski.drift + Access.Kawski.g
#guard_expr Access.Kawski.fields false =~ Access.Kawski.drift - Access.Kawski.g
#guard_expr Access.Kawski.D a T =~
  {p | ∃ (u : ℝ → ℝ) (f : ℝ → Access.Kawski.Four),
    AEMeasurable u (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ r ∂volume.restrict (Icc 0 T), |u r| ≤ a) ∧
    ContinuousOn f (Icc 0 T) ∧ f 0 = 0 ∧ f T = p ∧
    ∀ l r, 0 ≤ l → l ≤ r → r ≤ T →
      f r - f l = ∫ t in l..r, Access.Kawski.rhs (u t) (f t)}
#guard_expr Relax.exactTime Access.Kawski.fields T =~
  {p | ∃ w : Low.Trip Access.Kawski.fields 0 p, 0 < w.len ∧ w.time = T}
#guard_expr Alternating x a b σ 0 =~ (∃ r ∈ Ioo a b, 0 < σ*x r)
#guard_expr Alternating x a b σ (n+1) =~
  (∃ r ∈ Ioo a b, 0 < σ*x r ∧ Alternating x r b (-σ) n)
#guard_expr AtMost x a b n =~ (∀ s : ℝ, s^2 = 1 → ¬Alternating x a b s (n+1))
#check (prescribed_time (A := a) (T := T) :
    0 < a → 0 < T → (0:Access.Kawski.Four) ∈ interior (Access.Kawski.D a T))
#check (sign_obstruction (A := a) :
    0 < a → ∀ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p f, Input a t p f →
      AtMost (fun s => (f s).1) 0 t k → 0 ≤ (f t).2.2.2)
#check (approximation : ∀ᶠ s in 𝓝[>] (0:ℝ),
    Access.Kawski.D 1 s ⊆ closure (Relax.exactTime Access.Kawski.fields s))
#check (interior_recovery : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 < s → s < t →
    interior (Access.Kawski.D 1 s) ⊆ Low.all Access.Kawski.fields t)
#check (Access.Kawski.comparison :
    Low.STLC Access.Kawski.fields ∧ ¬ Low.Uniform Access.Kawski.fields)
end

section
open Two.Smoothing
variable (i : Kind) (b ν e t : ℝ) (q : ℕ)
#guard_expr mesh i e t =~ (2*min t (1-t)+e)^i.α
#guard_expr density i e t =~ mesh i e t / ∫ x in (0:ℝ)..1, mesh i e x
#guard_expr optimalRef i b =~ 1-1/b^i.power
#guard_expr signedModel i ν e b =~ 1-expense ν i (density i e)/((Astar ν i)^i.j*b^i.power)
#check (ref_exponent i b : optimalRef i b = 1-b^((1:ℤ)-(i.j:ℤ)))
#check (ref_negative i (b := b) : 0 < b → b < 1 → optimalRef i b < 0)
#check (fixed i (ν := ν) : 0 < ν →
    (Astar ν i)^i.j < expense ν i (density i (1/2000)) ∧
    Tendsto (fun s => expense ν i (density i s)) (𝓝[>] 0) (𝓝 ((Astar ν i)^i.j)))
#check (signed_gap i (ν := ν) (e := e) (b := b) :
    0 < ν → 0 < e → 0 < b → signedModel i ν e b < optimalRef i b)
#check (signed_limit i (ν := ν) (b := b) :
    0 < ν → 0 < b → Tendsto (fun s => signedModel i ν s b) (𝓝[>] 0) (𝓝 (optimalRef i b)))
#check (Two.Paper.allocation_cast i q : (Two.Paper.allocation i q:ℝ) = i.m*q)
#check Two.Smoothing.equal_mass
#check Two.Smoothing.verified_ref
#check Two.Paper.signed_examples
end


section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : ι → E → E) (a b c : E) (i : ι)
  (s : Low.Arc (F i) a b) (w : Low.Trip F b c) (U : Set E) (T : ℝ)
#check (s.pos : 0 < s.h)
#check (s.ode : ∀ t ∈ Icc 0 s.h, HasDerivWithinAt s.g (F i (s.g t)) (Icc 0 s.h) t)
#guard_expr (Low.Trip.nil (V := F) a).len =~ 0
#guard_expr (Low.Trip.nil (V := F) a).time =~ (0:ℝ)
#guard_expr (Low.Trip.cons i s w).len =~ w.len+1
#guard_expr (Low.Trip.cons i s w).time =~ s.h+w.time
#guard_expr (Low.Trip.cons i s w).On (· ∈ U) =~
  ((∀ t ∈ Icc 0 s.h, s.g t ∈ U) ∧ w.On (· ∈ U))
#guard_expr Low.Punctured F =~ (∀ t > (0:ℝ), insert (0:E) (Low.all F t) ∈ 𝓝 0)
#guard_expr Low.Towards F =~
  (∀ t > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), x = 0 ∨
    ∃ z : List (ι × ℝ), z ≠ [] ∧ Physical.duration z < t ∧ Low.Path F z x 0)
variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E]
#check (Low.C1_local (V := F) (U := U) (T := T) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  Low.Regular F → Low.Punctured F → 0 < T → U ∈ 𝓝 0 →
  ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:E) r, ∃ z : Low.Trip F 0 x,
    0 < z.len ∧ z.len ≤ max 5 (range F).ncard ∧ 0 < z.time ∧ z.time < T ∧ z.On (· ∈ U))
#check (Low.towards_uniform (V := F) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) → Low.Regular F → Low.Towards F →
  ∀ t > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:E) r,
    ∃ v : List (ι × ℝ), v ≠ [] ∧ v.length ≤ max 5 (Fintype.card ι) ∧
      changes v ≤ max 5 (Fintype.card ι) - 1 ∧
      0 < Physical.duration v ∧ Physical.duration v < t ∧ Low.Path F v x 0)
#guard_expr Low.germs F i =~ (F i : Germ (𝓝 (0:E)) E)
#check (Low.C1_germs (V := F) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  Low.Regular F → Low.STLC F → Low.Covers F (max 5 (range (Low.germs F)).ncard))
#check (Low.C1_germ_lists (V := F) (T := T) :
  (Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2) →
  Low.Regular F → Low.Punctured F → 0 < T →
  ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:E) r, ∃ w : List (ι × ℝ), w ≠ [] ∧
    w.length ≤ max 5 (range (Low.germs F)).ncard ∧
    changes w ≤ max 5 (range (Low.germs F)).ncard - 1 ∧
    (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧
    Physical.duration w < T ∧ Low.Path F w 0 x)
#check Low.STLC.plane_cases
#check Low.inserted_height
#check Low.crossing_limit
#check Low.Guard.graph_c1
#check Low.Guard.obstruction
end

section
open Two.Reduction
variable (G : Pair) (i : Kind) (S : NegativeWords G i) (k : ℕ)
  (N : ℕ → ℕ) (T E : ℕ → ℝ) (w : Table) (u t : ℝ)
#guard_expr pack ((u,t)::w) =~ prepend u t (pack w)
#guard_expr q w =~ live (pack w)
#guard_expr BoundedChanges S k N T =~ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    changes (S.trip n).schedule ≤ N n ∧ S.L n ≤ T n ∧ (N n:ℝ)*(T n)^(gamma k i) ≤ C)
#guard_expr effectiveCost S E =~ (fun n =>
    (q (S.trip n).schedule:ℝ)^i.power * E n / (S.L n)^(i.j+2))
#check (Reduction.count w : changes (pack w) = changes w ∧
    (w ≠ [] → (pack w).length = changes w + 1))
#check (Reduction.switches i w : (∀ p ∈ w, i.allows p.1) →
    i.m*(q w:ℝ) ≤ (changes w:ℝ)+i.m)
#check Reduction.read_tail
#check Reduction.any_cuts
#check (Reduction.affine :
  FromPhysical Affine.fields (Paper.centered Affine.Flow.modes Affine.Flow.ψ)
    4 (3/2) (2/3) (-17/3) (3/2))
#check (Reduction.quadratic :
  FromPhysical Quadratic.fields (Paper.centered Paper.Quad.modes Quadratic.S) 4 1 (1/2) (1/8) 1)
#check (Reduction.family : ∀ k : ℕ, 4 ≤ k →
  FromPhysical (Family.fields k) (Paper.centered (Family.fields k) Paper.Poly.ψ) k 1 (1/2) (1/2) 1)
end

section
open MeasureTheory Access.Kawski
variable (a T : ℝ) (u : ℝ → ℝ) (f : ℝ → Access.Kawski.Four)
#guard_expr Solves T u f =~
  (f 0 = 0 ∧ AbsolutelyContinuousOnInterval f 0 T ∧
    ∀ᵐ r ∂volume.restrict (Icc 0 T), HasDerivAt f (rhs (u r) (f r)) r)
#guard_expr odeEnds a T =~
  {q | ∃ (p : ℝ → ℝ) (g : ℝ → Access.Kawski.Four), Measurable p ∧
       (∀ r, |p r| ≤ a) ∧ Solves T p g ∧ g T = q}
#check (ode_eq (A := a) (T := T) : 0 ≤ a → 0 ≤ T → odeEnds a T = Access.Kawski.D a T)
#check (prescribed_ode (A := a) (T := T) :
  0 < a → 0 < T → (0:Access.Kawski.Four) ∈ interior (odeEnds a T))
end

section
open Two.Reduction Two.Paper
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  (F G : Pair) (k : ℕ) (c ν ν₁ β : ℝ) (i : Kind)
  (B : Coding V F i.allows) (S : NegativeWords G i)
  (E T z : ℕ → ℝ) (f : ℕ → ℕ)
  (a : State) (jP jM : ι) (w : List (ι × ℝ)) (t r : ℝ)
#check (S.neg : ∀ n, S.z n < 0)
#check (S.time : ∀ n, (S.trip n).time = 2*S.L n)
#check (S.small : Tendsto S.L atTop (𝓝[>] 0))
#guard_expr S.ScalarEnergy β E =~
  (∀ᶠ n in atTop, ∃ y, ∃ v : Trip (shadow G) i.allows 0 y,
    Trip.Paired (fun p p' => p.1 = p'.1) (S.trip n) v ∧ E n = β*v.energy)
#guard_expr (S.trip k).Peak r =~
  ((S.trip k).On (fun y => |y.1| ≤ r) ∧ ∀ b, (S.trip k).On (fun y => |y.1| ≤ b) → r ≤ b)
#guard_expr Reads B G k =~
  (∀ (times depth : ℕ → ℝ) (x : ℕ → List (ι × ℝ)), Tendsto times atTop (𝓝[>] 0) →
    (∀ᶠ n in atTop, depth n < 0 ∧ Physical.Path V (x n) 0 (0,0,depth n) ∧
      Physical.duration (x n) < times n) →
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ Y : NegativeWords G i,
      (∀ n, Y.z n = depth (n+d) ∧ (Y.trip n).labels = (B.convertWord (x (n+d))).map Prod.fst ∧
       changes (Y.trip n).schedule = changes (x (n+d)) ∧
       q (Y.trip n).schedule = q (B.convertWord (x (n+d))) ∧
       0 < Y.L n ∧ Y.L n ≤ times (n+d) ∧
       |2*Y.L n-Physical.duration (x (n+d))| ≤ K*(Physical.duration (x (n+d)))^2) ∧
      ∀ (N : ℕ → ℕ) (M : ℝ), 0 < M →
        (∀ᶠ n in atTop, changes (x n) ≤ N n ∧ (N n:ℝ)*(times n)^(gamma k i) ≤ M) →
        BoundedChanges Y k (fun n => N (n+d)) (fun n => times (n+d)))
#guard_expr FromPhysical F G k c ν ν₁ β =~
  (Reads (i := .ends) (discrete F) G k ∧ Reads (i := .interval) (interval F) G k ∧
    AnyCuts G k c ν ν₁ β)
#guard_expr AnyCuts G k c ν ν₁ β =~
  (∀ (j : Kind) (Y : NegativeWords G j),
    (∃ u : ℕ → ℕ, ∃ hu : StrictMono u, ∃ Q : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Q t) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Q s-Q t| ≤ ν*|s-t|) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫ t in (0:ℝ)..1, |Y.X (u n) t|^p)
        atTop (𝓝 (∫ t in (0:ℝ)..1, Q t^p))) ∧
      let a := ∫ t in (0:ℝ)..1, Q t^j.α
      let b := ∫ t in (0:ℝ)..1, Q t^(2*k)
      b ≤ Bstar ν k ∧ b ≤ Bstar ν k*(a/Astar ν j)^j.j ∧
      (∀ N T, BoundedChanges (Y.sub hu) k N T → 0 < b)) ∧
    (∃ E, Y.ScalarEnergy β E) ∧
    ∀ N T E A, BoundedChanges Y k N T → Y.ScalarEnergy β E →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, |Y.X n t|^j.α) atTop (𝓝 A) →
      price c ν ν₁ β j*A^j.j ≤ liminf (effectiveCost Y E) atTop)
#guard_expr physicalDepth k T z k =~ -z k / (T k)^(2*k+1)
variable (h : Record k T z f)
#check (h.strict : StrictMono f)
#check (h.realized :
  Tendsto (fun n => -z (f n)/(T (f n))^(2*k+1)) atTop
    (𝓝 (limsup (fun n => -z n/(T n)^(2*k+1)) atTop)))
#guard_expr FixedTail V jP jM w a t k r =~
  (w ≠ [] ∧ w.length+3 ≤ k+1 ∧ Physical.Path V w 0 a ∧
    ∀ b ∈ euclidean r, ∃ l u v : ℝ, 0 < l ∧ 0 < u ∧ 0 < v ∧
      Physical.Path V [(jP,l),(jM,u),(jP,v)] a b ∧
      let z := w ++ [(jP,l),(jM,u),(jP,v)]
      Physical.Path V z 0 b ∧ (∀ p ∈ z, 0 < p.2) ∧ changes z ≤ k ∧ Physical.duration z < t)
end

section
variable {ι : Type} [Fintype ι] (V : ι → Low.Plane → Low.Plane)
  (T : ℝ) (k : ℕ) (y : ℝ → Low.Plane)
#guard_expr Low.Plane =~ ℝ × ℝ
#guard_expr Low.orthant ι =~ {d : ι → ℝ | ∀ j, 0 < d j}
#guard_expr Low.Parametric V y k =~
  (∃ w : List (ι × (ℝ → ℝ)), w ≠ [] ∧ w.length ≤ k ∧
    (∀ p ∈ w, AnalyticAt ℝ p.2 0 ∧ p.2 0 = 0) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), Low.Path V (w.map (fun p => (p.1,p.2 r))) 0 (y r))
#guard_expr Low.Dip V =~
  (∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ (∀ᶠ r in 𝓝[>] (0:ℝ), g r < 0) ∧
    Low.Parametric V (fun r => (0,g r)) 3)
#check (Low.positive_cover (V := V) (T := T) (k := k) :
  Low.Regular V → ι → 0 < T → (∀ᶠ q in 𝓝 (0:Low.Plane), Low.Short V (T/2) k q) →
    (0:Low.Plane) ∈ interior (Low.reachable V T (k+1)))
#check (Low.analytic_excursion (V := V) :
  Low.Regular V → Low.STLC V → Low.Axis V → Low.Dip V)
#check (Low.axis_five (V := V) : Low.Regular V → Low.STLC V → Low.Axis V → Low.Covers V 5)
#check (Low.Spans.returns (V := V) (T := T) :
    Low.Spans V → Low.Regular V → 0 < T →
    ∃ i j : ι, i ≠ j ∧ ∃ c : ℝ × Low.Plane → (ι → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 ∈ Low.orthant ι ∧
      (∀ k, k ≠ i → k ≠ j → ∀ p, c p k = c 0 k) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        Function.Surjective (fderiv ℝ (Low.endpoint V (Low.order ι)) (r • c (r,0))) ∧
        ∀ᶠ y in 𝓝 (0:Low.Plane),
          let d := r • c (r,r⁻¹ • y)
          d ∈ Low.orthant ι ∧ Physical.duration (Low.itinerary (Low.order ι) d) < T ∧
            Low.Path V (Low.itinerary (Low.order ι) d) 0 y)
end

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
  (V : ι → E → E) (f : E → E)
#check (Low.one_curve (f := f) :
   AnalyticAt ℝ f 0 → ∀ᶠ T in 𝓝[>] (0:ℝ),
     Low.all (fun _ : Unit => f) T = (fun t => Low.flow f (t,0)) '' Ioo 0 T)
#check (Low.constant_bound (V := V) :
   Low.Regular V → Low.STLC V → (∀ i, ∀ᶠ x in 𝓝 0, V i x = V i 0) →
   Low.Covers V (Fintype.card ι))
#check (Low.minimal_failure (V := V) :
   Low.Regular V → Low.STLC V → ¬Low.Uniform V →
   3 ≤ Module.finrank ℝ E ∧ 2 ≤ (range (Low.germs V)).ncard ∧
     ∃ i, ¬∀ᶠ x in 𝓝 0, V i x = V i 0)
end

section
open Switching.Two.Reduction Switching.Two.Paper
variable (G : Pair) (β : ℝ) (i : Kind)
#guard_expr EffectiveCoarse G β i =~
  (∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip (shadow G) i.allows 0 b),
    b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
    0 < q w.schedule ∧ i.m*(q w.schedule:ℝ) ≤ (changes w.schedule:ℝ)+i.m ∧
    c₀*r^(i.j+2)/(q w.schedule:ℝ)^i.power ≤ β*w.energy)
#check (affine_coarse :
    ∀ i, EffectiveCoarse (centered Affine.Flow.modes Affine.Flow.ψ) (3/2) i)
#check (quadratic_coarse :
    ∀ i, EffectiveCoarse (centered Quad.modes Quadratic.S) 1 i)
#check (family_coarse : ∀ k : ℕ, 4 ≤ k →
    ∀ i, EffectiveCoarse (centered (Family.fields k) Poly.ψ) 1 i)
end

/-! Apply C.1 with precisely the states, time budget and target neighborhood
in the article. No decidability or finrank witnesses supplied by the reader. -/
section
variable {m n : ℕ} (hn : n = 1 ∨ n = 2)
  (V : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (hV : ∀ i, AnalyticAt ℝ (V i) 0)
  (hs : ∀ t > (0:ℝ), 0 ∈ interior (⋃ N : ℕ, Low.reach V t N))
  (T : ℝ) (hT : 0 < T)
#check (show ∃ r > (0:ℝ), ∀ x ∈ Metric.ball (0:EuclideanSpace ℝ (Fin n)) r,
    ∃ w : List (Fin m × ℝ), w ≠ [] ∧ w.length ≤ max 5 m ∧ changes w ≤ max 5 m - 1 ∧
      (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧
      Physical.duration w < T ∧ Low.Path V w 0 x from by
  simpa only [Fintype.card_fin] using
    Low.C1_lists (by rw [finrank_euclideanSpace_fin]; exact hn) V hV hs T hT)
#check (show ∃ w : List (Fin m × ℝ), w ≠ [] ∧ w.length ≤ max 5 m ∧
    (∀ p ∈ w, 0 < p.2) ∧ 0 < Physical.duration w ∧
    Physical.duration w < T ∧ Low.Path V w 0 0 from by
  simpa only [Fintype.card_fin] using
    Low.C1_return (by rw [finrank_euclideanSpace_fin]; exact hn)
      V hV (fun t ht => by rw [Low.all_reach]; exact hs t ht) hT)
end

section
variable {ι : Type} [Fintype ι] (V : ι → Low.Plane → Low.Plane) (W : ι → ℝ → ℝ)
#guard_expr Low.Spans V =~
  (∀ L : Low.Plane →L[ℝ] ℝ, L ≠ 0 → ∃ i, L (V i 0) < 0)
#guard_expr Low.Axis V =~
  ((∃ i, 0 < (V i 0).1 ∧ (V i 0).2 = 0) ∧ ∃ j, (V j 0).1 < 0 ∧ (V j 0).2 = 0)
#check (Low.line (V := W) : Low.Regular W → Low.STLC W → Low.Covers W 2)
#check (Low.plane (V := V) :
  Low.Regular V → Low.STLC V → Low.Covers V (max 5 (Fintype.card ι)))
end

section
open Two.Reduction
variable (w : Reduction.Table) (u v t s : ℝ) (G : Pair) (i : Kind)
  (a b : State) (z : Trip G i.allows a b)
#guard_expr pack [] =~ ([] : Reduction.Table)
#guard_expr prepend u t [] =~ [(u,t)]
#guard_expr prepend u t ((v,s)::w) =~
  (if u = v then (u,t+s)::w else (u,t)::(v,s)::w)
#guard_expr live [] =~ (0:ℕ)
#guard_expr live ((u,t)::w) =~ live w + (if u = -1 then 0 else 1)
#check (charge_iff (u := u) : PC u → (liveCharge u = 1 ↔ 0 < (1+u)/2))
#check (Reduction.realise z :
  z.On (Regular G) → ∃ y : Trip G i.allows a b,
    y.schedule = pack z.schedule ∧ y.time = z.time ∧ (∀ P, y.On P ↔ z.On P) ∧
    ∀ f : State → ℝ, Continuous f → y.active f = z.active f)
end

/-! The limiting density and the prefix budget are explicit. The smoothing
parameter is outside the limit. No equality between an allocated budget and
the number of actual changes is required. -/
section
open Two.Paper Two.Smoothing
variable {ι : Type} [DecidableEq ι] {Z : ι → State → State}
  (F G M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
  (k : ℕ) (i : Kind) (D : Coding Z F i.allows)
  (c ν ν₁ β d b e t μ E B : ℝ)
  (N : ℝ → ℕ) (ρ : ℝ → ℝ) (W : ℝ → Trip (scalar G) i.allows 0 0)
  (V : ℝ → ReturnWord G i) (U : ℝ → ReturnWord F i) (R : ℝ → List (ι × ℝ))
  (w : Schedules D k ν d E B N W V U R)
#guard_expr node i e t =~
  (e^(1+i.α)+((1+e)^(1+i.α)-e^(1+i.α))*t)^(1/(1+i.α))-e
#guard_expr expense ν i ρ =~ ∫ s in (0:ℝ)..1, (ν*min s (1-s))^2/(ρ s)^i.power
#guard_expr sampleRate k i b =~ b*(1/2:ℝ)^(gamma k i)/i.m
#guard_expr blocks k i μ t =~ ⌈μ/t^(gamma k i)⌉₊
#check (w.segments :
    ∀ L, Physical.Path Z (R L) 0 (0,(U L).e,(U L).z) ∧
      (U L).trip.schedule = D.convertWord (R L) ∧ ∀ p ∈ R L, 0 < p.2)
#check (w.controls :
    ∀ᶠ L in 𝓝[>] 0, R L ≠ [] ∧ ((R L).length:ℝ) ≤ i.m*N L + 1 ∧
      (changes (R L):ℝ) ≤ i.m*N L ∧ (W L).schedule = (V L).trip.schedule ∧
      (D.convertWord (R L)).map Prod.fst = (W L).labels ∧ |(U L).e| ≤ B*L^(2*k+2))
#check (w.physical : Tendsto (fun L => Physical.duration (R L)/(2*L)) (𝓝[>] 0) (𝓝 1))
#check (w.height : Tendsto (fun L => (U L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k)))
#guard_expr SmoothedTable D M g ψ k c ν ν₁ β d (1/2000) b =~
  (let K := price c ν ν₁ β i
   let C := Cstar ν d K k i
   let μ := sampleRate k i (b*C)
   let q := blocks k i μ
   let f := density i (1/2000)
   ∃ (W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0)
     (V : ℝ → ReturnWord (centered M ψ) i) (U : ℝ → ReturnWord F i)
     (B : ℝ) (R : ℝ → List (ι × ℝ)),
     Sampled (centered M ψ) g ψ f q k c ν ν₁ i W ∧
     Schedules D k ν d (K/μ^i.power * expense ν i f) B q W V U R ∧
     (∀ᶠ L in 𝓝[>] 0, changes (R L) ≤ allocation i (q L)) ∧
     let τ := fun L => Physical.duration (R L)
     let ratio := fun L => (allocation i (q L):ℝ)*(τ L)^(gamma k i)/C
     Tendsto ratio (𝓝[>] 0) (𝓝 b) ∧
     Tendsto (fun L => 1-1/(ratio L)^i.power) (𝓝[>] 0) (𝓝 (1-1/b^i.power)) ∧
     Tendsto (fun L => -(U L).z/(Rstar ν d k*(τ L)^(2*k+1)))
       (𝓝[>] 0) (𝓝 (1-expense ν i f/((Astar ν i)^i.j*b^i.power))) ∧
     1-expense ν i f/((Astar ν i)^i.j*b^i.power) < 1-1/b^i.power)
end

/-! Equations (2.4), (2.8), (4.1), (4.2) and the active error integral. -/
section
open Two.Paper
variable (G : Pair) (k n : ℕ) (i : Kind) (S : NegativeWords G i)
  (u t c ν ν₁ β d K M : ℝ) (a b : State) (hu : i.allows u)
  (s : Leg G u a b) (w : Trip G i.allows b 0)
  (p : State) (f : State → ℝ)
#guard_expr Kind.ends.allows =~ (fun u : ℝ => u = -1 ∨ u = 1)
#guard_expr Kind.interval.allows =~ (fun u : ℝ => -1 ≤ u ∧ u ≤ 1)
#guard_expr act G u p =~ (1-(1+u)/2) • G false p + ((1+u)/2) • G true p
#guard_expr s.integral f =~ ∫ r in (0:ℝ)..s.h, f (s.g r)
#guard_expr w.energy =~ w.total (fun j p => (1+j)/2*p.2.1^2)
#guard_expr (Trip.cons hu s w).energy =~
  (∫ r in (0:ℝ)..s.h, (1+u)/2*(s.g r).2.1^2) + w.energy
#guard_expr S.X n t =~ ((S.trip n).read (S.L n*t)).1/S.L n
#guard_expr ScaleLaw G k i =~
  (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in 𝓝[>] 0, ∀ {z : ℝ} (Y : Trip G i.allows 0 (0,0,z)),
    z < 0 → Y.time = 2*L → ∀ r, Y.Peak r →
    0 < r ∧ r ≤ L ∧ 0 < Y.liveCount ∧
    δ ≤ (Y.liveCount:ℝ)^i.power*L*r^(2*k-(i.j+2)) ∧
    δ ≤ ((Y.liveCount:ℝ)*L^(gamma k i))^i.power)
#check (ScaleLaw.compare (i := i) (k := k) (F := G) (M := M) :
    ScaleLaw G k i → 4 ≤ k → 0 < M →
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
    ∀ᶠ T in 𝓝[>] 0, ∀ {z L : ℝ} (Y : Trip G i.allows 0 (0,0,z)),
      z < 0 → Y.time = 2*L → L ≤ T → (Y.liveCount:ℝ)*T^(gamma k i) ≤ M →
      ∀ r, Y.Peak r → c₀*T ≤ r ∧ r ≤ L ∧
        c₁ ≤ (Y.liveCount:ℝ)*L^(gamma k i) ∧ (Y.liveCount:ℝ)*L^(gamma k i) ≤ M)
#check (Two.Paper.affine.scale :
   ∀ j, ScaleLaw (centered Affine.Flow.modes Affine.Flow.ψ) 4 j)
#check (Two.Paper.quadratic.scale :
   ∀ j, ScaleLaw (centered Quad.modes Quadratic.S) 4 j)
#guard_expr price c ν ν₁ β .ends =~ β*(2*c*(1-ν))^2/12
#guard_expr price c ν ν₁ β .interval =~ β*(2*c*ν*ν₁)^2/720
#guard_expr Astar ν i =~ (ν/2)^i.α/(1+i.α)
#guard_expr Bstar ν k =~ (ν/2)^(2*k)/(2*(k:ℝ)+1)
#guard_expr Rstar ν d k =~ d*Bstar ν k/2^(2*k+1)
#guard_expr Cstar ν d K k i =~
  (i.m^i.power * 2^(timePower k i) * (K*(Astar ν i)^i.j)/(d*Bstar ν k))^((i.power:ℝ)⁻¹)
end
