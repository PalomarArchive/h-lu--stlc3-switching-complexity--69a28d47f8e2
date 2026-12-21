module

public import AuxSeed.SharpJet
public import AuxSeed.TwoAffine
public import AuxSeed.TwoQuadratic
public import AuxSeed.TwoFamily

@[expose] public section

/-! The graph estimates keep constants uniform down to zero active weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}


theorem near_abs {X : Type*} [TopologicalSpace X] {a : X} {f : X → ℝ}
    (h : ContinuousAt f a) (hz : f a = 0) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 a, |f x| ≤ ε := by
  have h₀ : |f a| < ε := by simpa [hz]
  exact (h.abs.eventually (gt_mem_nhds h₀)).mono (fun _ hx => le_of_lt hx)

theorem rate_four {A B E D m p β d K : ℝ} (hD : 1/2 ≤ D) (hu : PC u)
    (hm : |m| ≤ K*(|x|^9+|y|^5))
    (hz : p+m = x^8*A+x^5*y*B+y^2*E)
    (hA : |A+d*D| ≤ ε/8) (hE : |E-β*D| ≤ ε/8)
    (hB : |x*B| ≤ ε/8) (hK : |K*x| ≤ ε/8) :
    |(1-wt u)*(m/D)+wt u*(p/D) - wt u*(β*y^2-d*|x|^8)| ≤
      ε*(wt u*y^2+|x|^8)+2*K*|y|^5 := by
  have he : 0 ≤ ε := by linarith only [hA,abs_nonneg (A+d*D)]
  obtain ⟨h₁,h₂⟩ := wt_mem hu
  have hD' : 0 < D := by linarith
  have h₃ : |1-2*wt u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ : |x^4*y| ≤ x^8+y^2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (x^4+y),sq_nonneg (x^4-y),sq_nonneg (x^4),
      sq_nonneg y]
  have h₅ : |(p+m)-D*(β*y^2-d*x^8)| ≤ ε/4*(x^8+y^2) := by
    rw [hz,show x^8*A+x^5*y*B+y^2*E-D*(β*y^2-d*x^8) =
      (A+d*D)*x^8+(x*B)*(x^4*y)+(E-β*D)*y^2 by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul (x*B),abs_mul (E-β*D),abs_of_nonneg (by positivity : 0 ≤ x^8),abs_of_nonneg (sq_nonneg y)]
    linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ x^8 by positivity),
      mul_le_mul_of_nonneg_right hE (sq_nonneg y),
      mul_le_mul hB h₄ (abs_nonneg _) (by positivity)]
  have h₆ : |m| ≤ ε/8*x^8+K*|y|^5 := by
    rw [abs_mul] at hK
    apply hm.trans
    rw [mul_add,pow_succ,abs_eight]
    linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (abs_nonneg x)).trans hK) (show 0 ≤ x^8 by positivity)]
  rw [abs_eight]
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 1/2)
  apply (mul_le_mul_of_nonneg_left hD (abs_nonneg _)).trans
  rw [← abs_of_pos hD',← abs_mul,abs_of_pos hD']
  rw [show ((1-wt u)*(m/D)+wt u*(p/D)-wt u*(β*y^2-d*x^8))*D =
    (1-2*wt u)*m+wt u*((p+m)-D*(β*y^2-d*x^8)) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h₁]
  linarith only [mul_le_of_le_one_left (abs_nonneg m) h₃,h₆,
    mul_le_mul_of_nonneg_left h₅ h₁,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ε*x^8 by positivity),
    show 0 ≤ ε*wt u*y^2 by positivity,show 0 ≤ ε*x^8 by positivity]

theorem VerticalJet.four {m p den : ℝ → ℝ → ℝ} {K β d : ℝ}
    {A B : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hk : 0 ≤ K)
    (hD : Continuous (Function.uncurry den)) (hd : den 0 0 = 1)
    (hm : ∀ᶠ q in 𝓝 (0:Plane), |m q.1 q.2| ≤ K*(|q.1|^9+|q.2|^5))
    (hA : Continuous A) (hB : Continuous B) (hE : Continuous (Function.uncurry E))
    (ha : A 0 = -d) (he : E 0 0 = β)
    (hz : ∀ x e, p x e+m x e = x^8*A x+x^5*e*B x+e^2*E x e)
    (hf : ∀ x e, (F false (x,e,0)).2.2 = m x e / den x e ∧
      (F true (x,e,0)).2.2 = p x e / den x e) :
    VerticalJet F 4 β d := by
  refine ⟨2*K,by positivity,?_⟩
  intro ε hε
  have hd₀ : Function.uncurry den (0:Plane) = 1 := hd
  have he' : Function.uncurry E (0:Plane) = β := he
  have hs : (0:ℝ) < ε/8 := by positivity
  have hd' : (1/2:ℝ) < Function.uncurry den (0:Plane) := by rw [hd₀]; norm_num
  filter_upwards [hm,hD.continuousAt.eventually (lt_mem_nhds hd'),
    near_abs (f := fun q : Plane => A q.1+d*Function.uncurry den q) (by fun_prop)
      (by simp [hd₀,ha]) hs,
    near_abs (f := fun q : Plane => Function.uncurry E q-β*Function.uncurry den q)
      (by fun_prop) (by simp [hd₀,he']) hs,
    near_abs (f := fun q : Plane => q.1*B q.1) (by fun_prop) (by simp) hs,
    near_abs (f := fun q : Plane => K*q.1) (by fun_prop) (by simp) hs]
    with q h₀ h₁ h₂ h₃ h₄ h₅ u hu
  simp only [act,Prod.snd_add,Prod.smul_snd,smul_eq_mul,(hf _ _).1,(hf _ _).2]
  exact rate_four (D := den q.1 q.2) (le_of_lt h₁) hu h₀ (hz _ _) h₂ h₃ h₄ h₅

end ProofSeedSwitching.Two
