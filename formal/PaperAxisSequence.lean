module
public import MCSSStatementBase

public import PaperTheorems

@[expose] public section

/-! Realize the manuscript's selection of a single limit μ in original
physical time for a finite scaled budget λ, with shrinking slack. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open NegativeWords
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

structure AxisSequence (G : Pair) (i : Kind) (k : ℕ) (x : ℝ) where
  T : ℕ → ℝ
  N : ℕ → ℕ
  z : ℕ → ℝ
  small : Tendsto T atTop (𝓝[>] 0)
  scaled : Tendsto (fun n => (N n:ℝ)*(T n)^(gamma k i)) atTop (𝓝 x)
  reached : ∀ᶠ n in atTop, z n < 0 ∧ (0,0,z n) ∈ reach G i.allows (T n) (N n)

namespace AxisSequence
variable (p : AxisSequence G i k x)

theorem nonneg (p : AxisSequence G i k x) : 0 ≤ x := by
  apply ge_of_tendsto p.scaled
  filter_upwards [p.small.eventually small_pos] with n hn
  positivity

structure Selected (p : AxisSequence G i k x) (S : NegativeWords F i) (σ : ℕ → ℕ) : Prop where
  strict : StrictMono σ
  same : S.z = p.z ∘ σ
  bounded : S.Bounded k
  limits : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
    ∀ n, S.L n ≤ (1+u n)/2*p.T (σ n) ∧ S.countScale k n ≤ sampleRate k i (x+u n)

include p in
theorem select (D : Chart G F) (J : Shape F k) :
    ∃ (σ : ℕ → ℕ) (S : NegativeWords F i), p.Selected S σ := by
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hv (n : ℕ) : ∀ᶠ j in atTop, ∃ (L : ℝ) (w : Trip F i.allows 0 (0,0,p.z j)),
      Descent J L w ∧ L ≤ (1+u n)/2*p.T j ∧
      (w.len:ℝ)*L^(gamma k i) ≤ x+u n ∧
      (w.liveCount:ℝ)*L^(gamma k i) ≤ sampleRate k i (x+u n) := by
    have hx := p.nonneg
    have hp := hu n
    have h₀ : x < x+u n/2 := by linarith
    have hc := D.counted J i (hx.trans h₀.le)
      (show x+u n/2 < x+u n by linarith) (show 1 < 1+u n by linarith)
    filter_upwards [p.reached,p.scaled.eventually_lt_const h₀,p.small.eventually hc]
      with j hj h₁ h₂
    obtain ⟨L,w,Q,hw,hl,hl',_,hq,hq'⟩ := h₂ h₁.le hj.1 hj.2
    have hL := hw.pos
    have hm := i.mpos
    refine ⟨L,w,hw,hl,hl',?_⟩
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold sampleRate; positivity)
      (kind_pos i).ne').mp
    rw [sampleRate_power]
    exact Trip.count_le hL hq hq'
  obtain ⟨σ,hσ,h₁⟩ := extraction_forall_of_eventually hv
  choose L w hw hl hn hq using h₁
  have ht : Tendsto (p.T ∘ σ) atTop (𝓝 0) :=
    (p.small.mono_right nhdsWithin_le_nhds).comp hσ.tendsto_atTop
  have hh : Tendsto L atTop (𝓝[>] 0) := by
    have hb := ((hu'.const_add 1).div_const 2).mul ht
    rw [mul_zero] at hb
    exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (Eventually.of_forall fun n => (hw n).pos.le) (Eventually.of_forall hl),
        Eventually.of_forall fun n => (hw n).pos⟩
  let S : NegativeWords F i :=
    ⟨p.z ∘ σ,L,w,fun n => (hw n).neg,fun n => (hw n).time,hh⟩
  refine ⟨σ,S,hσ,rfl,⟨x+1,add_pos_of_nonneg_of_pos p.nonneg one_pos,?_⟩,u,hu',
    fun n => ⟨hl n,hq n⟩⟩
  exact (hu'.eventually_lt_const one_pos).mono fun n h => (hn n).trans (add_le_add_right h.le x)
end AxisSequence

namespace AxisSequence
variable {p : AxisSequence G i k x}

theorem Selected.sub (h : p.Selected S σ) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    p.Selected (S.sub hτ) (σ ∘ τ) := by
  obtain ⟨u,hu,hh⟩ := h.limits
  exact ⟨h.strict.comp hτ,congrArg (fun f : ℕ → ℝ => f ∘ τ) h.same,h.bounded.sub hτ,
    u ∘ τ,hu.comp hτ.tendsto_atTop,fun n => hh (τ n)⟩

theorem Selected.count_limit (h : p.Selected S σ) (hμ : Tendsto (S.countScale k) atTop (𝓝 μ)) :
    μ ≤ x/(i.m*2^(gamma k i)) := by
  obtain ⟨u,hu,hh⟩ := h.limits
  have ht := (((hu.const_add x).mul_const ((1/2:ℝ)^(gamma k i))).div_const i.m)
  rw [add_zero] at ht
  rw [show x/(i.m*2^(gamma k i)) = x*(1/2:ℝ)^(gamma k i)/i.m by
    rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
    ring]
  exact le_of_tendsto_of_tendsto hμ ht (Eventually.of_forall fun n => (hh n).2)

theorem limiting_from (p : AxisSequence G i k x) (D : Chart G F) (A : Jet J)
    (q : LocalEstimate A i)
    (h : Key F k A.β A.d) :
    A.threshold i ≤ x ∧ ∃ (σ : ℕ → ℕ) (S : NegativeWords F i) (Q : ℝ → ℝ) (μ : ℝ),
      p.Selected S σ ∧ μ ≤ x/(i.m*2^(gamma k i)) ∧
      NecessaryLimit S A Q μ (limsup (S.depthScale k) atTop) := by
  obtain ⟨σ,S,hs⟩ := p.select D J
  obtain ⟨τ,hτ,Q,μ,hu⟩ := S.necessary_from A q h hs.bounded
  have hh := hs.sub hτ
  have hm := hh.count_limit hu.rate
  have hp := i.mpos
  have hc : A.threshold i ≤ x := by
    rw [A.criticalRate_eq,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hu.necessary.trans hm)
  refine ⟨hc,_,_,Q,μ,hh,hm,?_⟩
  rw [hu.depth.limsup_eq]
  exact hu

theorem limiting (p : AxisSequence G i k x) (D : Chart G F) (A : Jet J)
    (h : Key F k A.β A.d) :
    A.threshold i ≤ x ∧ ∃ (σ : ℕ → ℕ) (S : NegativeWords F i) (Q : ℝ → ℝ) (μ : ℝ),
      p.Selected S σ ∧ μ ≤ x/(i.m*2^(gamma k i)) ∧
      NecessaryLimit S A Q μ (limsup (S.depthScale k) atTop) :=
  p.limiting_from D A (direct_estimate A i) h

end AxisSequence

theorem AxisSequence.depth_from (p : AxisSequence G i k x) (D : Chart G F) (A : Jet J)
    (q : LocalEstimate A i)
    (h : Key F k A.β A.d) :
    0 ≤ limsup (fun n => -p.z n/(p.T n)^(2*k+1)) atTop ∧
    limsup (fun n => -p.z n/(p.T n)^(2*k+1)) atTop ≤
      radiusProfile A.depth (A.threshold i) i.power x := by
  let r := radiusProfile A.depth (A.threshold i) i.power
  let v := fun n => -p.z n/(p.T n)^(2*k+1)
  have h₀ : ∀ᶠ n in atTop, 0 ≤ v n := by
    filter_upwards [p.small.eventually small_pos,p.reached] with n hT hn
    exact (div_pos (neg_pos.mpr hn.1) (pow_pos hT _)).le
  have h₁ (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, v n ≤ r (x+ε)+ε := by
    have hx : x < x+ε/2 := by linarith
    have hu := D.sequence_axis_from A h i q (p.nonneg.trans hx.le)
      (show x+ε/2 < x+ε by linarith) he
    filter_upwards [p.small.eventually small_pos,p.scaled.eventually_lt_const hx,
      p.small.eventually hu,p.reached] with n hT hn ht hz
    exact (div_le_iff₀ (pow_pos hT _)).mpr (ht _ hn.le _ hz.1 hz.2).2
  have h₂ := isBoundedUnder_of_eventually_le (h₁ 1 one_pos)
  have h₃ := isBoundedUnder_of_eventually_ge h₀
  refine ⟨le_limsup_of_le h₂ (fun b hb => (h₀.and hb).exists.elim
    fun _ h => h.1.trans h.2),?_⟩
  have hc : Continuous (fun ε => r (x+ε)+ε) :=
    ((profile_cont (r := A.depth) (p := i.power) (A.threshold_pos i)).comp
      (continuous_const.add continuous_id')).add continuous_id'
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (small_pos.mono fun ε he =>
    limsup_le_of_le h₃.isCoboundedUnder_le (h₁ ε he))

theorem AxisSequence.depth (p : AxisSequence G i k x) (D : Chart G F) (A : Jet J)
    (h : Key F k A.β A.d) :
    0 ≤ limsup (fun n => -p.z n/(p.T n)^(2*k+1)) atTop ∧
    limsup (fun n => -p.z n/(p.T n)^(2*k+1)) atTop ≤
      radiusProfile A.depth (A.threshold i) i.power x :=
  p.depth_from D A (direct_estimate A i) h

end Switching.Two.Paper
