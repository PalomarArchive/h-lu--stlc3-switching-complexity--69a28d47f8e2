module
public import MCSSStatementBase

public import PaperTraceBridge
public import PaperLocalBound

@[expose] public section

/-! A single subsequence for all the scalar limits, sharp moment
inequalities, active count and scalar cost. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
open NegativeWords
variable {J₀ : Shape G k} {A₀ : Jet J₀} {S : NegativeWords G i}
  {Q : ℝ → ℝ} {V : ℕ → ℝ → ℝ}


def ScalarReads (S : NegativeWords G i) (ψ : ℝ → ℝ) (c : ℝ) (V : ℕ → ℝ → ℝ) :=
  ∀ᶠ n in atTop, ∃ p, ∃ w : Trip (shadow G) i.allows 0 p,
    Synchronized (S.trip n) w ∧ V n = scaledY ψ c (S.L n) w

theorem scalar_reads (S : NegativeWords G i) (J : Shape G k) (ψ : ℝ → ℝ) (c : ℝ) :
    ∃ V, ScalarReads S ψ c V := by
  let P := fun (n : ℕ) (y : ℝ → ℝ) => ∃ p, ∃ w : Trip (shadow G) i.allows 0 p,
    Synchronized (S.trip n) w ∧ y = scaledY ψ c (S.L n) w
  have h (n : ℕ) : ∃ y, (∃ y, P n y) → P n y := by
    by_cases he : ∃ y, P n y
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨0,fun h => False.elim (he h)⟩
  choose V hv using h
  refine ⟨V,?_⟩
  filter_upwards [S.small.eventually J.scalar_exists] with n hn
  obtain ⟨p,w,hw⟩ := hn (S.trip n) i.pc (S.time n)
  exact hv n ⟨_,p,w,hw,rfl⟩

structure ComparisonLimit (S : NegativeWords G i) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (c ν : ℝ) (J : Shape G k) (Q : ℝ → ℝ) : Prop where
  estimates : ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ ∀ᶠ n in atTop, ∀ {p}
    {v : Trip (shadow G) i.allows 0 p}, Synchronized (S.trip n) v →
      TraceBridge J g ψ c ν K R (S.L n) (S.trip n) v
  exists_read : ∃ V, ScalarReads S ψ c V
  uniform : ∀ V, ScalarReads S ψ c V → TendstoUniformlyOn V (fun t => Q t^2) atTop Domain
  trace : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {p} {v : Trip (shadow G) i.allows 0 p},
    Synchronized (S.trip n) v → ∀ {s p'}, v.Trace s p' →
      |transverse ψ p'/(c*(S.L n)^2)-(Q (s/S.L n))^2| < ε

theorem Normal.comparison_limit (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    {J : Shape (centered M ψ) k} (hc : J.c₀ = c) {S : NegativeWords (centered M ψ) i}
    (h : S.Signed J Q) :
    ComparisonLimit S g ψ c ν J Q := by
  obtain ⟨K,R,hK,hR,hb⟩ := N.bridges D₀ J hc
  have ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ {p}
      {v : Trip (shadow (centered M ψ)) i.allows 0 p}, Synchronized (S.trip n) v →
      ∀ {s p'}, v.Trace s p' →
        |transverse ψ p'/(c*(S.L n)^2)-(Q (s/S.L n))^2| < ε := by
    intro ε he
    filter_upwards [S.descents J,S.small.eventually hb,h _ (half_pos he),
      S.small.eventually (small_mul ((K+R)/c) (half_pos he))] with n hw hb' h₁ h₂ p v hv s p' hs
    obtain ⟨p'',ht',hi⟩ := ((hb' hw).2 hv).near hs
    exact (abs_sub_le _ (J.scaleY (S.L n) p'') _).trans_lt
      ((add_lt_add_of_lt_of_le (hi.trans_lt h₂) (h₁ ht')).trans_eq (add_halves _))
  refine ⟨⟨K,R,hK,hR,?_⟩,scalar_reads S J ψ c,?_,ht⟩
  · filter_upwards [S.descents J,S.small.eventually hb] with n hw hb'
    exact (hb' hw).2
  intro V hv
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [ht ε he,hv,S.descents J,S.small.eventually hb] with n hn h₀ hw hb' t hₜ
  obtain ⟨p,v,hp,hv'⟩ := h₀
  have hs := hn hp (((hb' hw).2 hp).scalar.trace hw.pos hₜ)
  rw [mul_div_cancel_left₀ _ hw.pos.ne'] at hs
  rw [hv',dist_comm,Real.dist_eq]
  exact hs

structure TraceLimit (S : NegativeWords G i) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (c ν : ℝ) {J : Shape G k} (A : Jet J) (Q : ℝ → ℝ) : Prop where
  curve : Curve ν Q
  comparison : ComparisonLimit S g ψ c ν J Q
  in_measure : TendstoInMeasure (volume.restrict Domain) S.absX atTop Q
  power : ∀ r : ℝ, 0 < r →
    Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.absX n t-Q t|^r) atTop (𝓝 0)
  moments : ∀ r : ℝ, 0 < r →
    Tendsto (fun n => ∫ t in (0:ℝ)..1, |S.X n t|^r) atTop (𝓝 (moment Q r))
  bound : highMomentLimit Q k ≤ Bstar ν k
  ratio : highMomentLimit Q k ≤ Bstar ν k*(moment Q i.α/Astar ν i)^i.j
  occupied : S.Bounded k → 0 < highMomentLimit Q k
  energy : ∃ E, S.ScalarEnergy A.β E
  local_cost : S.Bounded k → ∀ E, S.ScalarEnergy A.β E →
    A.K i*(moment Q i.α)^i.j ≤ liminf (S.cost E) atTop

theorem Normal.trace_limit (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    {J : Shape (centered M ψ) k} (hc : J.c₀ = c) (hν : J.ν = ν) (A : Jet J)
    (hβ : A.β = β) (hK : A.K i = price c ν ν₁ β i)
    {S : NegativeWords (centered M ψ) i} (hQ : Curve J.ν Q) (h : S.Approximates J Q) :
    TraceLimit S g ψ c ν A Q := by
  have hh := h.converges hQ
  obtain ⟨hb,hr⟩ := hh.bounds J
  refine ⟨hν ▸ hQ,N.comparison_limit D₀ hc (h.signed hQ),h.in_measure hQ,
    fun _ h₁ => (h.power hQ h₁).2,fun _ h₁ => h.moments hQ h₁,
    by rwa [hν] at hb,by rwa [hν] at hr,hh.positive J,S.scalar_exists J _,?_⟩
  exact fun h₁ _ hE => Selection.estimate N D₀ A i hβ hK hh h₁ hE

theorem Normal.joint (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    {J : Shape (centered M ψ) k} (hc : J.c₀ = c) (hν : J.ν = ν) (A : Jet J)
    (hβ : A.β = β) (hK : A.K i = price c ν ν₁ β i)
    (h : Key (centered M ψ) k A.β A.d)
    (S : NegativeWords (centered M ψ) i) (hb : S.Bounded k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ (Q : ℝ → ℝ) (μ : ℝ),
      TraceLimit (S.sub hσ) g ψ c ν A Q ∧
      NecessaryLimit (S.sub hσ) A Q μ (limsup (S.depthScale k) atTop) := by
  obtain ⟨τ,hτ,hz⟩ := S.depth_subseq J h A.βpos A.dpos
  obtain ⟨l,hl,μ,hp,hμ⟩ := (hb.sub hτ).scale_subseq J (h.scale J A.βpos A.dpos i)
  obtain ⟨σ,hσ,Q,hQ,ha⟩ := ((S.sub hτ).sub hl).limit J
  exact ⟨_,hτ.comp (hl.comp hσ),Q,μ,N.trace_limit D₀ hc hν A hβ hK hQ ha,
    (ha.converges hQ).forces_from A (Selection.estimate N D₀ A i hβ hK) h (((hb.sub hτ).sub hl).sub hσ)
      hQ (hz.comp (hl.comp hσ).tendsto_atTop) hp (hμ.comp hσ.tendsto_atTop)⟩

end Switching.Two.Paper
