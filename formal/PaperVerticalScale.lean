module
public import MCSSStatementBase

public import PaperDilation

@[expose] public section

/-! The analytic vertical component after scaling, including all
positive integer exponents k ≥ 4. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}

theorem fourth_factor (hk : 4 ≤ k) (s x e a b c : ℝ) :
    (s*x)^(2*k)*a+(s*x)^(k+1)*(s^2*e)*b+(s^2*e)^2*c =
      s^4*(s^(2*k-4)*x^(2*k)*a+s^(k-1)*x^(k+1)*e*b+e^2*c) := by
  have h₁ : s^(2*k) = s^4*s^(2*k-4) := by rw [← pow_add,show 4+(2*k-4) = 2*k by omega]
  have h₂ : s^(k+1) = s^2*s^(k-1) := by rw [← pow_add,show 2+(k-1) = k+1 by omega]
  rw [mul_pow,mul_pow (s) x (k+1),h₁,h₂]
  ring

theorem vertical (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    Order (fun p => H p.1 p.2.1) (fun p => β*(p.2.1-c*p.1^2)^2) 4 := by
  obtain ⟨A,B,C,hA,hB,hC,_,hc,he⟩ := D.decompose N.vertical
  obtain ⟨E,hE⟩ := transverse_error D
  let U := fun q : Space => ((dilation q).1,q.1^2*E q)
  refine ⟨fun q => q.1^(2*k-4)*q.2.1^(2*k)*A (dilation q).1+
    q.1^(k-1)*q.2.1^(k+1)*E q*B (dilation q).1+(E q)^2*C (U q),?_⟩
  intro p
  obtain ⟨h₁,h₂,h₃⟩ := hE p
  have hu : AnalyticAt ℝ U (0,p) := analytic_shift h₁
  have hz : U (0,p) = 0 := by simp [U]
  have h₄ : AnalyticAt ℝ (fun q => C (U q)) (0,p) :=
    AnalyticAt.comp (f := U) (g := C) (by rw [hz]; exact hC) hu
  have ha : AnalyticAt ℝ (fun q : Space => q.1^(2*k-4)*q.2.1^(2*k)) (0,p) := by fun_prop
  have hb : AnalyticAt ℝ (fun q : Space => q.1^(k-1)*q.2.1^(k+1)) (0,p) := by fun_prop
  refine ⟨((ha.mul (analytic_on_x hA p)).add ((hb.mul h₁).mul (analytic_on_x hB p))).add
    ((h₁.pow 2).mul h₄),?_,?_⟩
  · have hk := D.order
    simp only [hz,hc,h₂,zero_pow (show 2*k-4 ≠ 0 by omega),zero_pow (show k-1 ≠ 0 by omega),
      zero_mul,zero_add,mul_comm β]
  have ht := hu.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually he,h₃] with q hq hq'
  change H (dilation q).1 (ψ (dilation q).1+q.1^2*E q) =
    (dilation q).1^(2*k)*A (dilation q).1+
      (dilation q).1^(k+1)*(q.1^2*E q)*B (dilation q).1+(q.1^2*E q)^2*C (U q) at hq
  rw [← hq',add_sub_cancel] at hq
  rw [hq,hq']
  exact fourth_factor D.order _ _ _ _ _ _

theorem Order.correction {a b A : State → ℝ} {n : ℕ} (h : Order a b n)
    (hn : n < 5) (ha : AnalyticAt ℝ A 0) :
    Order (fun p => a p+A p*p.2.2) b n := by
  obtain ⟨R,hr⟩ := h
  refine ⟨fun q => R q+q.1^(5-n)*A (dilation q)*q.2.2.2,?_⟩
  intro p
  obtain ⟨h₀,h₁,h₂⟩ := hr p
  have hh : AnalyticAt ℝ (fun q => A (dilation q)) (0,p) :=
    AnalyticAt.comp (f := dilation) (g := A) (by simp; exact ha) (analytic_dilation p)
  refine ⟨h₀.add (((show AnalyticAt ℝ (fun q : Space => q.1^(5-n)) (0,p)
    by fun_prop).mul hh).mul (show AnalyticAt ℝ (fun q : Space => q.2.2.2) (0,p) by fun_prop)),
    by simp [h₁,zero_pow (Nat.sub_pos_of_lt hn).ne'],?_⟩
  filter_upwards [h₂] with q hq
  have he : q.1^5 = q.1^n*q.1^(5-n) := by rw [← pow_add,Nat.add_sub_of_le hn.le]
  rw [hq,show (dilation q).2.2 = q.1^5*q.2.2.2 by rfl,he]
  ring

def model (κ c β : ℝ) : Pair
  | false, _ => (-1,0,0)
  | true, p => (1,κ*p.1,β*(p.2.1-c*p.1^2)^2)

def adjust (s : ℝ) (p : State) : State := (p.1,s*p.2.1,s^4*p.2.2)

def Scaled (M : Pair) (κ c β : ℝ) (R : ℝ → Pair) : Prop :=
  R 0 = model κ c β ∧ ∀ p : State,
    (∀ j, AnalyticAt ℝ (fun q : Space => R q.1 j q.2) (0,p)) ∧
    ∀ᶠ q in 𝓝 ((0:ℝ),p), ∀ u : ℝ,
      act M u (dilation q) = adjust q.1 (act (R q.1) u q.2)

theorem scaled (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ R, Scaled M (2*c*ν) c β R := by
  obtain ⟨a,b,ha,hb,h⟩ := N.rates
  obtain ⟨A,hA⟩ := (horizontal N D).correction (by decide : 1 < 5) ha
  obtain ⟨B,hB⟩ := (vertical N D).correction (by decide : 4 < 5) hb
  let R : ℝ → Pair := fun s j p => if j then (1,A (s,p),B (s,p)) else (-1,0,0)
  refine ⟨R,?_,?_⟩
  · funext j p
    cases j <;> simp [R,model,(hA p).2.1,(hB p).2.1]
  intro p
  refine ⟨?_,?_⟩
  · intro j
    cases j
    · exact analyticAt_const
    exact analyticAt_const.prod ((hA p).1.prod (hB p).1)
  have ht := (analytic_dilation p).continuousAt.tendsto
  rw [dilation_zero] at ht
  filter_upwards [ht.eventually h,(hA p).2.2,(hB p).2.2] with q hq h₁ h₂ u
  rw [hq,h₁,h₂]
  ext <;> simp [adjust,R,act,wt] <;> ring

end Blowup

end Switching.Two.Paper
