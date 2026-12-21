module
public import MCSSStatementBase

public import PaperTraceResults
public import PaperAxisResults

@[expose] public section

/-! Select the limsup in physical time first. Extracting the chart, moment and count subsequences keeps this same limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory NegativeWords
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ Q : ℝ → ℝ} {k n : ℕ} {i : Kind} {c ν ν₁ β d x δ μ : ℝ}
  {J : Shape G k} {A : Jet J} {z T u : ℕ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords G i}

def physicalDepth (k : ℕ) (T z : ℕ → ℝ) (n : ℕ) := -z n/(T n)^(2*k+1)

structure Record (k : ℕ) (T z : ℕ → ℝ) (σ : ℕ → ℕ) : Prop where
  strict : StrictMono σ
  realized : Tendsto (physicalDepth k T z ∘ σ) atTop (𝓝 (limsup (physicalDepth k T z) atTop))

lemma Record.sub {τ : ℕ → ℕ} (h : Record k T z σ) (hτ : StrictMono τ) :
    Record k T z (σ ∘ τ) :=
  ⟨h.strict.comp hτ,h.realized.comp hτ.tendsto_atTop⟩

theorem physical_limsup (C : Chart F G) (A : Jet J) (h : Key G k A.β A.d)
    (ht : Tendsto T atTop (𝓝[>] 0))
    (hz : ∀ᶠ n in atTop, z n < 0 ∧ (0,0,z n) ∈ allReach F i.allows (T n)) :
    limsup (physicalDepth k T z) atTop ∈ Icc 0 A.depth ∧ ∃ σ, Record k T z σ := by
  have hl : ∀ᶠ n in atTop, 0 ≤ physicalDepth k T z n := by
    filter_upwards [ht.eventually small_pos,hz] with n hT hn
    exact (div_pos (neg_pos.mpr hn.1) (pow_pos hT _)).le
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, physicalDepth k T z n ≤ A.depth+ε := by
    filter_upwards [ht.eventually small_pos,ht.eventually (C.sequence_full_axis A h i hε),hz]
      with n hT hp hn
    exact (div_le_iff₀ (pow_pos hT _)).mpr (hp _ hn.1 hn.2)
  obtain ⟨τ,hτ,hτ'⟩ := exists_seq_tendsto_limsup
    (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le (hu 1 one_pos))
  obtain ⟨ρ,hρ,hσ⟩ := strictMono_subseq_of_tendsto_atTop hτ'
  have hs : Record k T z (τ ∘ ρ) := ⟨hσ,hτ.comp hρ.tendsto_atTop⟩
  refine ⟨⟨ge_of_tendsto hs.realized (hσ.tendsto_atTop.eventually hl),?_⟩,_,hs⟩
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto hs.realized (hσ.tendsto_atTop.eventually (hu _ hε))

theorem compare_limsup (hr : Record k T z σ) (ht : Tendsto T atTop (𝓝[>] 0))
    (hz : S.z = z ∘ σ) (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ n, S.L n ≤ (1+u n)/2*T (σ n))
    (hd : Tendsto (S.depthScale k) atTop (𝓝 δ)) :
    limsup (physicalDepth k T z) atTop * 2^(2*k+1) ≤ δ := by
  have hh := hd.mul ((hu.const_add 1).pow (2*k+1))
  simp only [add_zero,one_pow,mul_one] at hh
  apply le_of_tendsto_of_tendsto (hr.realized.mul_const _) hh
  filter_upwards [S.small.eventually small_pos,
    hr.strict.tendsto_atTop.eventually (ht.eventually small_pos)] with n hL hT
  simp only [Function.comp_apply,physicalDepth,depthScale,hz]
  have hneg : 0 < -z (σ n) := by simpa [hz] using neg_pos.mpr (S.neg n)
  have h₁ : 0 < 1+u n := by nlinarith [hb n]
  have h₂ : 2*S.L n ≤ T (σ n)*(1+u n) := by linarith [hb n]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ (2*k+1)
  rw [mul_pow,mul_pow] at h₃
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ hneg.le]

theorem select_unrestricted (C : Chart F G) (J : Shape G k)
    (hr : Record k T z σ) (ht : Tendsto T atTop (𝓝[>] 0))
    (hz : ∀ᶠ n in atTop, z n < 0 ∧ (0,0,z n) ∈ allReach F i.allows (T n)) :
    ∃ τ : ℕ → ℕ, ∃ W : NegativeWords G i, Record k T z τ ∧ W.z = z ∘ τ ∧
      ∃ u, Tendsto u atTop (𝓝 0) ∧ ∀ n, W.L n ≤ (1+u n)/2*T (τ n) := by
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he (n : ℕ) : ∀ᶠ j in atTop, ∃ (L : ℝ) (w : Trip G i.allows 0 (0,0,z (σ j))),
      Descent J L w ∧ L ≤ (1+u n)/2*T (σ j) := by
    filter_upwards [hr.strict.tendsto_atTop.eventually hz,
      hr.strict.tendsto_atTop.eventually
        (ht.eventually (C.descend J (lt_add_of_pos_right (1:ℝ) (hu n))))]
      with m hm hp
    obtain ⟨N,hN⟩ := mem_iUnion.mp hm.2
    obtain ⟨L,w,h₁,h₂,_⟩ := hp i.pc hm.1 hN
    exact ⟨L,w,h₁,h₂⟩
  obtain ⟨τ,hτ,hτ'⟩ := extraction_forall_of_eventually he
  choose L w hw hl using hτ'
  have hr' := hr.sub hτ
  have ht' := (ht.mono_right nhdsWithin_le_nhds).comp hr'.strict.tendsto_atTop
  have hh := ((hu'.const_add 1).div_const 2).mul ht'
  rw [mul_zero] at hh
  have hL : Tendsto L atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun n => (hw n).pos.le) (Eventually.of_forall hl),
      Eventually.of_forall fun n => (hw n).pos⟩
  exact ⟨σ ∘ τ,⟨z ∘ σ ∘ τ,L,w,fun n => (hw n).neg,fun n => (hw n).time,hL⟩,
    hr',rfl,u,hu',hl⟩

def AxisSequence.restrict (p : AxisSequence F i k x) (hσ : StrictMono σ) :
    AxisSequence F i k x where
  T := p.T ∘ σ
  N := p.N ∘ σ
  z := p.z ∘ σ
  small := p.small.comp hσ.tendsto_atTop
  scaled := p.scaled.comp hσ.tendsto_atTop
  reached := hσ.tendsto_atTop.eventually p.reached

theorem AxisSequence.finite_record (p : AxisSequence F i k x) (C : Chart F G)
    (A : Jet J) (h : Key G k A.β A.d) :
    ∃ τ : ℕ → ℕ, ∃ W : NegativeWords G i, Record k p.T p.z τ ∧ p.Selected W τ := by
  have hz : ∀ᶠ n in atTop, p.z n < 0 ∧ (0,0,p.z n) ∈ allReach F i.allows (p.T n) :=
    p.reached.mono fun n hn => ⟨hn.1,mem_iUnion.mpr ⟨p.N n,hn.2⟩⟩
  obtain ⟨_,σ,hσ⟩ := physical_limsup C A h p.small hz
  obtain ⟨τ,W,hτ⟩ := (p.restrict hσ.strict).select C J
  exact ⟨σ ∘ τ,W,hσ.sub hτ.strict,hσ.strict.comp hτ.strict,hτ.same,hτ.bounded,hτ.limits⟩

end Switching.Two.Paper
