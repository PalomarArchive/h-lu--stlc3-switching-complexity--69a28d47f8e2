module
public import MCSSStatementBase

public import SharpSlice

@[expose] public section

/-! Verified jets and exact constants in the three physical examples. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}


namespace Affine

theorem wm_small : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝 (0:Plane),
    |wm q.1 q.2| ≤ K*(|q.1|^9+|q.2|^5) := by
  let M := |tail_size 0 0|+1
  have hp : 0 < M := by unfold M; positivity
  have hM : Function.uncurry tail_size (0:Plane) < M :=
    (le_abs_self _).trans_lt (lt_add_one _)
  have h₀ : |(0:Plane).2| < 1 := by simp
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [tail_size_cont.continuousAt.eventually (gt_mem_nhds hM),
    (continuous_snd (X := ℝ) (Y := ℝ)).abs.continuousAt.eventually (gt_mem_nhds h₀)]
    with q ht he
  obtain ⟨x,e⟩ := q
  change tail_size x e < M at ht
  change |e| < 1 at he
  have h₁ := (tail_estimate x e).trans (mul_le_mul_of_nonneg_right ht.le (by positivity))
  have h₂ := (abs_sub_le (wm x e) (e^6) 0)
  simp only [sub_zero,abs_pow] at h₂
  have h₃ := pow_le_pow_of_le_one (abs_nonneg e) he.le (show 5 ≤ 6 by decide)
  have h₄ := pow_le_pow_of_le_one (abs_nonneg e) he.le (show 5 ≤ 9 by decide)
  change |wm x e| ≤ (M+1)*(|x|^9+|e|^5)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ hp.le,
    show 0 ≤ |x|^9 by positivity]

theorem vertical : VerticalJet model 4 (3/2) (369589791/1120) := by
  obtain ⟨K,hk,hm⟩ := wm_small
  exact VerticalJet.four (den := den) (m := wm) (p := wp) hk (continuous_const.sub (continuous_const.mul coord.cp.continuous))
    den0 hm lift_cont.1 lift_cont.2.1 lift_cont.2.2 (by rw [jet.1]; ring) jet.2
    sum_exact graph_rates

theorem coefficients : ∃ (J : Shape model 4) (A : Jet J),
    J.c₀ = 3/2 ∧ J.ν = 2/3 ∧ A.ν₁ = -17/3 ∧ A.β = 3/2 ∧ A.d = 369589791/1120 ∧
      J.k₁ = 1 ∧ A.k₂ = -34/3 := by
  obtain ⟨J,hB,hv⟩ := named
  let A : Jet J := ⟨3/2,369589791/1120,-51/8,by norm_num,by norm_num,by norm_num,
    hB.symm ▸ B_smooth,hv.symm ▸ v_smooth,hv.symm ▸ v_deriv,vertical⟩
  refine ⟨J,A,?_⟩
  norm_num [Shape.c₀,Shape.ν,Jet.ν₁,Shape.k₁,Jet.k₂,Shape.p₀,wt,hB,hv,A,B,v,den0,b0,d0]
end Affine

namespace Quadratic

theorem vertical : VerticalJet model 4 1 (7/16) := by
  apply VerticalJet.four (K := 0) (m := fun _ _ => 0) (p := wp) (den := fun _ _ => 1)
    (A := lift0) (B := lift1) (E := lift2) le_rfl continuous_const rfl
    (Eventually.of_forall (fun q => by simp)) _ _ _ _ _ _ graph_rates
  · unfold lift0; fun_prop
  · unfold lift1; fun_prop
  · unfold Function.uncurry lift2; fun_prop
  · norm_num [lift0]
  · norm_num [lift2]
  · intro x e; exact add_zero _

theorem coefficients : ∃ (J : Shape model 4) (A : Jet J),
    J.c₀ = 1 ∧ J.ν = 1/2 ∧ A.ν₁ = 1/8 ∧ A.β = 1 ∧ A.d = 7/16 ∧
      J.k₁ = 1 ∧ A.k₂ = 1/8 := by
  obtain ⟨J,hB,hv⟩ := named
  have hb : ContDiffAt ℝ 1 B 0 := by unfold B D; fun_prop
  have hh : ContDiffAt ℝ 1 v 0 := by unfold v B D; fun_prop (disch := norm_num)
  let A : Jet J := ⟨1,7/16,1/9,by norm_num,by norm_num,by norm_num,
    hB.symm ▸ hb,hv.symm ▸ hh,hv.symm ▸ v_deriv,vertical⟩
  refine ⟨J,A,?_⟩
  norm_num [Shape.c₀,Shape.ν,Jet.ν₁,Shape.k₁,Jet.k₂,Shape.p₀,wt,hB,hv,A,B,v,D]
end Quadratic

namespace Family

theorem exact_vertical (k : ℕ) (q : State) (u : ℝ) :
    (act (model k) u q).2.2 = wt u*(q.2.1^2-|q.1|^(2*k)) := by
  rcases q with ⟨x,e,w⟩
  simp [act,minus,plus,(even_two_mul k).pow_abs x]

theorem vertical (k : ℕ) : VerticalJet (model k) k 1 1 := by
  refine ⟨0,le_rfl,?_⟩
  intro ε hε
  filter_upwards with q u hu
  have := (wt_mem hu).1
  simp only [exact_vertical,one_mul,sub_self,abs_zero,zero_mul,add_zero]
  positivity

theorem coefficients (k : ℕ) (hk : 4 ≤ k) : ∃ (J : Shape (model k) k) (A : Jet J),
    J.c₀ = 1 ∧ J.ν = 1/2 ∧ A.ν₁ = 1/2 ∧ A.β = 1 ∧ A.d = 1 ∧
      J.k₁ = 1 ∧ A.k₂ = 1/2 := by
  obtain ⟨J,hB,hv⟩ := named k hk
  have hb : ContDiffAt ℝ 1 B 0 := by unfold B; fun_prop
  have hh : ContDiffAt ℝ 1 v 0 := by unfold v; fun_prop (disch := norm_num)
  let A : Jet J := ⟨1,1,4/9,by norm_num,by norm_num,by norm_num,
    hB.symm ▸ hb,hv.symm ▸ hh,hv.symm ▸ v_deriv,vertical k⟩
  refine ⟨J,A,?_⟩
  norm_num [Shape.c₀,Shape.ν,Jet.ν₁,Shape.k₁,Jet.k₂,Shape.p₀,wt,hB,hv,A,B,v]
end Family

end Switching.Two
