module

public import AuxSeed.MatrixLevel
public import AuxSeed.MatrixGradeJ
public import AuxSeed.MatrixGradeX
public import AuxSeed.MatrixGradeY
public import AuxSeed.MatrixGradeZ

@[expose] public section

/-! A divisibility statement for analytic germs, with an arbitrary
real parameter and other variables allowed. This is stronger than an
estimate at individual parameter values. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v a b c p s g j : E → ℝ} {q : E} {m n : ℕ}

def Expansion (q : E) (u : E → ℝ) (n : ℕ) (a b : E → ℝ) : Prop :=
  ∃ t : E → ℝ, AnalyticAt ℝ t q ∧ ∀ᶠ x in 𝓝 q, a x = b x + (u x)^n*t x

namespace Expansion

theorem agree (hab : a =ᶠ[𝓝 q] b) (u : E → ℝ) (n : ℕ) : Expansion q u n a b :=
  ⟨fun _ => 0,analyticAt_const,hab.mono fun _ h => by simp [h]⟩

theorem congr (h : Expansion q u n a b) (ha : ∀ᶠ t in 𝓝 q, a t = p t)
    (hb : ∀ᶠ t in 𝓝 q, b t = s t) : Expansion q u n p s := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨w,hw,?_⟩
  filter_upwards [he,ha,hb] with x hx h₁ h₂
  rwa [← h₁,← h₂]

theorem chain (h : Expansion q u n a b) (hc : Expansion q u n b c) :
    Expansion q u n a c := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨z,hz,hz'⟩ := hc
  refine ⟨fun t => w t + z t, hw.add hz,?_⟩
  filter_upwards [he,hz'] with x hx h₁
  rw [hx,h₁]
  ring

theorem trim (h : Expansion q u n a b) (hu : AnalyticAt ℝ u q) (hm : m ≤ n) :
    Expansion q u m a b := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨fun t => (u t)^(n-m)*w t, (hu.pow _).mul hw,?_⟩
  filter_upwards [he] with x hx
  rw [hx,← mul_assoc,← pow_add,Nat.add_sub_of_le hm]

theorem value (h : Expansion q u n a b) (hu : u q = 0) (hn : 0 < n) : a q = b q := by
  obtain ⟨w,hw,he⟩ := h
  simpa [hu,zero_pow hn.ne'] using he.self_of_nhds

theorem divide_pow {d : ℕ} (h : Expansion q u n a (fun x => (u x)^m * g x))
    (hd : Expansion q u d b (fun _ => 1)) (hdp : 0 < d) (hu : AnalyticAt ℝ u q) (hz : u q = 0)
    (hg : AnalyticAt ℝ g q) (hb : AnalyticAt ℝ b q) (hn : n ≤ m+d) :
    Expansion q u n (fun t => a t/b t) (fun x => (u x)^m * g x) := by
  have hb₀ : b q = 1 := hd.value hz hdp
  have hb₁ := hb.continuousAt.eventually_ne (show b q ≠ 0 by rw [hb₀]; norm_num)
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨z,hz',he'⟩ := hd
  refine ⟨fun x => (w x - u x^(m+d-n)*g x*z x)/b x,
    (hw.sub (((hu.pow _).mul hg).mul hz')).div hb (by rw [hb₀]; norm_num),?_⟩
  filter_upwards [he,he',hb₁] with x hx hy hne
  have hh : (u x)^n*(u x)^(m+d-n) = u x^m*u x^d := by
    rw [← pow_add,Nat.add_sub_of_le hn,pow_add]
  rw [hx]
  field_simp
  rw [hy]
  linear_combination (g x*z x)*hh

theorem divide (h : Expansion q u n a (fun x => (u x)^m * g x))
    (hd : Expansion q u 4 b (fun _ => 1)) (hu : AnalyticAt ℝ u q) (hz : u q = 0)
    (hg : AnalyticAt ℝ g q) (hb : AnalyticAt ℝ b q) (hn : n ≤ m+4) :
    Expansion q u n (fun t => a t/b t) (fun x => (u x)^m * g x) :=
  h.divide_pow hd (by decide) hu hz hg hb hn

theorem bigO (h : Expansion q u n a b) :
    (fun x => a x - b x) =O[𝓝 q] (fun x => (u x)^n) := by
  obtain ⟨w,hw,he⟩ := h
  refine Asymptotics.IsBigO.of_bound (|w q|+1) ?_
  have h₁ := hw.continuousAt.abs.eventually (gt_mem_nhds
    (show |w q| < |w q|+1 by linarith))
  filter_upwards [he,h₁] with x hx h'
  simp only [hx,add_sub_cancel_left,Real.norm_eq_abs,abs_mul,mul_comm (|w q|+1)]
  exact mul_le_mul_of_nonneg_left h'.le (abs_nonneg _)

end Expansion

def correction (r y : ℝ) :=
  87*(y^2/4+9*r^2*y^3/8-474617*r^4*y^4/2016)

theorem base_expansion (hu : AnalyticAt ℝ u q) (hv : AnalyticAt ℝ v q) :
    Expansion q u 4 (fun t => base (u t^2*v t) 0) (fun _ => 1) := by
  refine ⟨fun t => correction (u t) (v t),by unfold correction; fun_prop,?_⟩
  filter_upwards with x
  unfold base f correction
  ring

end ProofSeedSwitching.Two.Affine.Flow
