module
public import MCSSStatementBase

public import TwoShape

@[expose] public section

/-! Local bounds from the exact vertical polynomials. In the affine coordinates
the minus derivative need not vanish identically. Its positive sixth power and
its degree-nine remainder suffice for the two different estimates below. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

abbrev Plane := ℝ × ℝ
theorem abs_eight (x : ℝ) : |x|^8 = x^8 := by exact Even.pow_abs (by decide : Even 8) x
theorem abs_six (x : ℝ) : |x|^6 = x^6 := by exact Even.pow_abs (by decide : Even 6) x

def LowTail (m : ℝ → ℝ → ℝ) (K : ℝ) (x e : ℝ) :=
  -x^8/16 ≤ m x e ∧ m x e ≤ x^8+e^2/4 ∧ m x e ≤ K*(|x|^9+|e|^5)

theorem tame_tail {m R : ℝ → ℝ → ℝ}
    (hr : Continuous (Function.uncurry R))
    (hm : ∀ x e, |m x e-e^6| ≤ R x e*(|x|^9+|e|^9)) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ᶠ q in 𝓝 (0 : Plane), LowTail m K q.1 q.2 := by
  let K := |R 0 0| + 2
  have hk : 2 ≤ K := by unfold K; linarith [abs_nonneg (R 0 0)]
  have h1 : Function.uncurry R (0:Plane) < K := by
    change R 0 0 < |R 0 0| + 2
    linarith [le_abs_self (R 0 0)]
  have h2 : ∀ᶠ q in 𝓝 (0 : Plane), K*|q.1| < 1/16 ∧ K*|q.2|^3 < 1 ∧
      |q.2| < 1 ∧ 2*|q.2|^4 < 1/4 := by
    have h3 : IsOpen {q : Plane | K*|q.1| < 1/16 ∧ K*|q.2|^3 < 1 ∧
        |q.2| < 1 ∧ 2*|q.2|^4 < 1/4} := by
      simp only [ofPred_and]
      refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
      all_goals apply isOpen_lt <;> fun_prop
    exact h3.mem_nhds (by norm_num)
  refine ⟨K,hk,?_⟩
  filter_upwards [hr.continuousAt.eventually (gt_mem_nhds h1),h2] with q hq h
  rcases q with ⟨x,e⟩
  change R x e < K at hq
  rcases h with ⟨h3,h4,h5,h6⟩
  change K*|x| < 1/16 at h3
  change K*|e|^3 < 1 at h4
  change |e| < 1 at h5
  change 2*|e|^4 < 1/4 at h6
  have hx : K*|x|^9 ≤ x^8/16 := by
    rw [← abs_eight]
    linarith only [mul_le_mul_of_nonneg_right h3.le (pow_nonneg (abs_nonneg x) 8)]
  have he : K*|e|^9 ≤ e^6 := by
    rw [← abs_six]
    linarith only [mul_le_mul_of_nonneg_right h4.le (pow_nonneg (abs_nonneg e) 6)]
  have ha : 2*e^6 ≤ e^2/4 := by
    rw [← abs_six,← sq_abs e]
    linarith only [mul_le_mul_of_nonneg_right h6.le (sq_nonneg |e|)]
  have hb : 2*e^6 ≤ K*|e|^5 := by
    rw [← abs_six,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h5.le (pow_nonneg (abs_nonneg e) 5),
      mul_le_mul_of_nonneg_right hk (pow_nonneg (abs_nonneg e) 5)]
  obtain ⟨hl,hu⟩ := abs_le.mp ((hm x e).trans
    (mul_le_mul_of_nonneg_right hq.le (by positivity)))
  exact ⟨by linarith only [hl,hx,he],by linarith only [hu,hx,he,ha,show 0 ≤ x^8 by positivity],
    by linarith only [hu,hb,he]⟩

theorem sum_bounds {z : ℝ → ℝ → ℝ} {A B : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hE : Continuous (Function.uncurry E))
    (ha : A 0 ∈ Ioo (-999999:ℝ) (-3/8)) (he : E 0 0 ∈ Ioo (3/4:ℝ) 2)
    (hz : ∀ x e, z x e = x^8*A x + x^5*e*B x + e^2*E x e) :
    ∀ᶠ q in 𝓝 (0:Plane), q.2^2/2-1000000*q.1^8 ≤ z q.1 q.2 ∧
      z q.1 q.2 ≤ 3*q.2^2-5*q.1^8/16 := by
  have hxc : Continuous (fun q : Plane => q.1*B q.1) := by fun_prop
  have h0 : |(0:Plane).1*B (0:Plane).1| < 1/16 := by norm_num
  have hE0 : Function.uncurry E (0:Plane) ∈ Ioo (3/4:ℝ) 2 := he
  filter_upwards [(hA.comp (continuous_fst (Y := ℝ))).continuousAt (x := (0:Plane)) |>.eventually_mem
    (Icc_mem_nhds ha.1 ha.2), hE.continuousAt.eventually_mem (Icc_mem_nhds hE0.1 hE0.2),
    hxc.abs.continuousAt.eventually (gt_mem_nhds h0)] with q h1 h2 h3
  rcases q with ⟨x,e⟩
  change A x ∈ Icc (-999999:ℝ) (-3/8) at h1
  change E x e ∈ Icc (3/4:ℝ) 2 at h2
  change |x*B x| < 1/16 at h3
  have hc : |x^5*e*B x| ≤ (x^8+e^2)/16 := by
    rw [show x^5*e*B x = (x*B x)*(x^4*e) by ring, abs_mul]
    apply (mul_le_mul_of_nonneg_right h3.le (abs_nonneg _)).trans
    have ht : |x^4*e| ≤ x^8+e^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x^4-e),sq_nonneg (x^4+e),sq_nonneg (x^4)]
    linarith
  change e^2/2-1000000*x^8 ≤ z x e ∧ z x e ≤ 3*e^2-5*x^8/16
  rw [hz]
  have hx : 0 ≤ x^8 := by positivity
  have hy := sq_nonneg e
  constructor
  · linarith only [hx,hy,(abs_le.mp hc).1,mul_le_mul_of_nonneg_left h1.1 hx,
      mul_le_mul_of_nonneg_left h2.1 hy]
  · linarith only [hy,(abs_le.mp hc).2,mul_le_mul_of_nonneg_left h1.2 hx,
      mul_le_mul_of_nonneg_left h2.2 hy]

theorem slice_four {m p den : ℝ → ℝ → ℝ} {K : ℝ}
    (hk : 2 ≤ K)
    (hr : ∀ᶠ q in 𝓝 (0:Plane), den q.1 q.2 ∈ Icc (1/2:ℝ) 2)
    (hm : ∀ᶠ q in 𝓝 (0:Plane), LowTail m K q.1 q.2)
    (hz : ∀ᶠ q in 𝓝 (0:Plane), q.2^2/2-1000000*q.1^8 ≤ p q.1 q.2 + m q.1 q.2 ∧
      p q.1 q.2 + m q.1 q.2 ≤ 3*q.2^2-5*q.1^8/16)
    (hf : ∀ x e, (F false (x,e,0)).2.2 = m x e/den x e ∧
      (F true (x,e,0)).2.2 = p x e/den x e) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝 (0:Plane), Slice F 4 M q.1 q.2 := by
  let M := 2*K + 3000000
  have hM : 3000000 ≤ M := by unfold M; linarith
  refine ⟨M,?_⟩
  filter_upwards [hr,hm,hz] with q h1 h2 h3
  rcases q with ⟨x,e⟩
  change den x e ∈ Icc (1/2:ℝ) 2 at h1
  change LowTail m K x e at h2
  change e^2/2-1000000*x^8 ≤ p x e + m x e ∧
      p x e + m x e ≤ 3*e^2-5*x^8/16 at h3
  obtain ⟨ha,hb,hc⟩ := h2
  obtain ⟨hl,hh⟩ := h1
  have hd : 0 < den x e := by linarith
  have hx : 0 ≤ x^8 := by positivity
  have hy := sq_nonneg e
  have hm0 : 1500000 ≤ M*den x e := by nlinarith
  have hm1 : K ≤ M*den x e := by unfold M; nlinarith
  change Slice F 4 M x e
  simp only [Slice, (hf x e).1,(hf x e).2,show 2*4=8 by rfl,abs_eight]
  refine ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_,(le_div_iff₀ hd).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · linarith only [hx,ha,mul_le_mul_of_nonneg_right hm0 hx]
  · change m x e ≤ M*(|x|^9+|e|^5)*den x e
    linarith only [hc,mul_le_mul_of_nonneg_right hm1 (show 0 ≤ |x|^9+|e|^5 by positivity)]
  · linarith only [hb,h3.1,hx,mul_le_mul_of_nonneg_right hh hy,mul_le_mul_of_nonneg_right hm0 hx]
  · linarith only [ha,h3.2,hy,mul_le_mul_of_nonneg_right hh hx,mul_le_mul_of_nonneg_right hm0 hy]


end Switching.Two
