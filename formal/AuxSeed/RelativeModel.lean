module

public import AuxSeed.ActiveClock
public import AuxSeed.CompareCost
public import AuxSeed.SharpModels

@[expose] public section

/-! First-order control of vertical remainders on the graph. The extra
fourth power covers the degree-six minus field in the polynomial chart
of the affine model. It will be estimated on the full clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

variable {K : ℝ}

def tail4 (k : ℕ) (q : State) := if k = 4 then q.2.1^4 else 0
def rawCost (k : ℕ) (u : ℝ) (q : State) := wt u*errSq q+highMoment k q+tail4 k q
def predicted (k : ℕ) (β d u : ℝ) (q : State) := wt u*(β*errSq q-d*highMoment k q)

theorem tail4_nonneg (k : ℕ) (q : State) : 0 ≤ tail4 k q := by
  unfold tail4; split <;> positivity

theorem raw_nonneg (k : ℕ) (hu : PC u) (q : State) : 0 ≤ rawCost k u q :=
  add_nonneg (add_nonneg (mul_nonneg (wt_mem hu).1 (sq_nonneg _))
    (pow_nonneg (abs_nonneg _) _)) (tail4_nonneg k q)

theorem tail4_cont (k : ℕ) : Continuous (tail4 k) := by
  unfold tail4
  by_cases h : k = 4
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; fun_prop

theorem raw_cont (k : ℕ) (u : ℝ) : Continuous (rawCost k u) :=
  ((continuous_const.mul cont_err).add (cont_high k)).add (tail4_cont k)
theorem predicted_cont (k : ℕ) (β d u : ℝ) : Continuous (predicted k β d u) :=
  continuous_const.mul ((continuous_const.mul cont_err).sub (continuous_const.mul (cont_high k)))

def Relative (F : Pair) (k : ℕ) (β d : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ q in 𝓝 (0:Plane), ∀ u, PC u →
    |(act F u (q.1,q.2,0)).2.2-predicted k β d u (q.1,q.2,0)| ≤
      K*‖q‖*rawCost k u (q.1,q.2,0)

theorem near_linear {f : Plane → ℝ} (h : ContDiffAt ℝ 1 f 0) (hf : f 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝 (0:Plane), |f q| ≤ K*‖q‖ := by
  obtain ⟨K,S,hS,hl⟩ := h.exists_lipschitzOnWith
  refine ⟨K,by positivity,?_⟩
  filter_upwards [hS] with q hq
  simpa only [hf,sub_zero,Real.norm_eq_abs] using hl.norm_sub_le hq (mem_of_mem_nhds hS)

theorem Relative.four {m p den : ℝ → ℝ → ℝ} {K β d : ℝ}
    {A B : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hk : 0 ≤ K)
    (hD : ContDiffAt ℝ 1 (Function.uncurry den) 0) (hd : den 0 0 = 1)
    (hm : ∀ᶠ q in 𝓝 (0:Plane), |m q.1 q.2| ≤ K*(|q.1|^9+|q.2|^5))
    (hA : ContDiffAt ℝ 1 A 0) (hB : ContDiffAt ℝ 1 B 0)
    (hE : ContDiffAt ℝ 1 (Function.uncurry E) 0)
    (ha : A 0 = -d) (he : E 0 0 = β)
    (hz : ∀ x e, p x e+m x e = x^8*A x+x^5*e*B x+e^2*E x e)
    (hf : ∀ x e, (F false (x,e,0)).2.2 = m x e / den x e ∧
      (F true (x,e,0)).2.2 = p x e / den x e) :
    Relative F 4 β d := by
  have hd₀ : Function.uncurry den (0:Plane) = 1 := hd
  have he' : Function.uncurry E (0:Plane) = β := he
  obtain ⟨a,ha',ha₀⟩ := near_linear (f := fun q => A q.1+d*Function.uncurry den q)
    ((hA.comp (0:Plane) contDiffAt_fst).add (contDiffAt_const.mul hD)) (by simp [ha,hd₀])
  obtain ⟨b,hb',hb₀⟩ := near_linear (f := fun q => q.1*B q.1)
    (contDiffAt_fst.mul (hB.comp (0:Plane) contDiffAt_fst)) (by simp)
  obtain ⟨e,he'',he₀⟩ := near_linear (f := fun q => Function.uncurry E q-β*Function.uncurry den q)
    (hE.sub (contDiffAt_const.mul hD)) (by simp [hd₀,he'])
  let M := 8*(1+a+b+e+K)
  have hM : 1 ≤ M := by unfold M; linarith
  refine ⟨M,hM,?_⟩
  have hd' : (1/2:ℝ) < Function.uncurry den (0:Plane) := by rw [hd₀]; norm_num
  filter_upwards [hm,hD.continuousAt.eventually (lt_mem_nhds hd'),ha₀,hb₀,he₀]
    with q h₀ h₁ h₂ h₃ h₄ u hu
  have hl {r : ℝ} (h : r ≤ 1+a+b+e+K) : r*‖q‖ ≤ M*‖q‖/8 := by
    unfold M; linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg q)]
  have h₅ : |K*q.1| ≤ M*‖q‖/8 := by
    rw [abs_mul,abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left (norm_fst_le q) hk).trans (hl (by linarith))
  have h₆ := rate_four (D := den q.1 q.2) (le_of_lt h₁) hu h₀ (hz _ _)
    (h₂.trans (hl (by linarith))) (h₄.trans (hl (by linarith)))
    (h₃.trans (hl (by linarith))) h₅
  have h₇ : 2*K*|q.2|^5 ≤ M*‖q‖*q.2^4 := by
    rw [pow_succ,Even.pow_abs (by decide : Even 4)]
    have heq : |q.2| ≤ ‖q‖ := norm_snd_le q
    have hh : 2*K ≤ M := by unfold M; linarith
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hh heq (abs_nonneg _)
      (zero_le_one.trans hM)) (by positivity : 0 ≤ q.2^4)]
  simp only [act,Prod.snd_add,Prod.smul_snd,smul_eq_mul,(hf _ _).1,(hf _ _).2,
    predicted,rawCost,errSq,highMoment,tail4,ite_true,show 2*4=8 by rfl]
  linarith only [h₆,h₇]

end ProofSeedSwitching.Two
