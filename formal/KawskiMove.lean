module
public import MCSSStatementBase

public import RankKawski
public import MeanTransfer

@[expose] public section

/-! Constant controls in the four-dimensional comparison on page 3.
A move records its exact time and the increment of the last coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

def pair (A : ℝ) (i : Bool) : Four → Four :=
  drift + (if i then A else -A) • g

lemma pair_reg (A : ℝ) : Regular (pair A) := by
  intro i
  exact (drift_analytic _).add (analyticAt_const (v := (if i then A else -A) • g 0))

lemma pair_one : pair 1 = fields := by
  funext i
  cases i <;> simp [pair,fields,sub_eq_add_neg]

def rhs (u : ℝ) (q : Four) : Four := (u,q.1,q.1^3,q.2.2.1^2-q.2.1^7)

lemma velocity_eq (A p : ℝ) (q : Four) :
    avg p (pair A false q) (pair A true q) = rhs ((2*p-1)*A) q := by
  ext <;> simp [avg,pair,drift,g,rhs] <;> ring

lemma weight (ha : 0 < A) (hb : |b| ≤ A) :
    (1+b/A)/2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  constructor
  · have : -1 ≤ b/A := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  have : b/A ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
  linarith

def Move (A t x y z X Y Z w : ℝ) : Prop := ∀ v : ℝ,
  ∃ m : Trip (mix (pair A)) (x,y,z,v) (X,Y,Z,v+w), m.time = t

lemma Move.stay (A x y z : ℝ) : Move A 0 x y z x y z 0 := by
  intro v
  rw [add_zero]
  exact ⟨.nil _,rfl⟩

lemma Move.join (h₁ : Move A t x y z X Y Z w) (h₂ : Move A s X Y Z x' y' z' v) :
    Move A (t+s) x y z x' y' z' (w+v) := by
  intro u
  obtain ⟨a,ha⟩ := h₁ u
  obtain ⟨c,hc⟩ := h₂ (u+w)
  obtain ⟨m,_,hm⟩ := a.append c
  rw [← add_assoc]
  exact ⟨m,by rw [hm,ha,hc]⟩

def cost (Y Z : ℝ → ℝ) (d : ℝ) := ∫ t in (0:ℝ)..d, Z t^2 - Y t^7

theorem move_of_solution {u : ℝ} (ha : 0 < A) (hu : |u| ≤ A) (hd : 0 < d)
    (X Y Z : ℝ → ℝ)
    (hx : ∀ r : ℝ, HasDerivAt X u r)
    (hy : ∀ r : ℝ, HasDerivAt Y (X r) r)
    (hz : ∀ r : ℝ, HasDerivAt Z (X r^3) r) :
    Move A d (X 0) (Y 0) (Z 0) (X d) (Y d) (Z d) (cost Y Z d) := by
  let i : Physical.Weight := ⟨_,weight ha hu⟩
  have he (q) : mix (pair A) i q = rhs u q := by
    rw [Relax.mix,velocity_eq]
    congr 1
    change (2*((1+u/A)/2)-1)*A = u
    field_simp
    ring
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun r => (hy r).continuousAt
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun r => (hz r).continuousAt
  have hc : Continuous (fun r => Z r ^ 2 - Y r ^ 7) := by fun_prop
  intro v
  let f := fun r => (X r,Y r,Z r,v+cost Y Z r)
  have hf (r : ℝ) (_ : r ∈ Icc 0 d) :
      HasDerivWithinAt f (mix (pair A) i (f r)) (Icc 0 d) r := by
    rw [he]
    have hw : HasDerivAt (cost Y Z) (Z r ^ 2 - Y r ^ 7) r :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact ((hx r).prodMk ((hy r).prodMk ((hz r).prodMk
      (HasDerivAt.const_add v hw)))).hasDerivWithinAt
  exact ⟨.cons i ⟨d,hd,f,by simp [f,cost],rfl,hf⟩ (.nil _),by simp [Trip.time]⟩

lemma hold (ha : 0 < A) (ht : 0 ≤ t) (y : ℝ) : Move A t 0 y 0 0 y 0 (-t*y^7) := by
  rcases ht.eq_or_lt with rfl | hp
  · simpa using Move.stay A 0 y 0
  have h := move_of_solution ha (u := 0) (by simpa using ha.le) hp (fun _ => 0)
    (fun _ => y) (fun _ => 0) (fun r => hasDerivAt_const r _)
    (fun r => hasDerivAt_const r _) (fun r => by simpa using hasDerivAt_const r (0:ℝ))
  simpa [cost,smul_eq_mul] using h

lemma cost_bound {f g : ℝ → ℝ} (hd : 0 ≤ d)
    (hy : ∀ r ∈ Icc 0 d, |f r| ≤ Y) (hz : ∀ r ∈ Icc 0 d, |g r| ≤ Z) :
    |cost f g d| ≤ d*(Z^2+Y^7) := by
  have h (r : ℝ) (hr : r ∈ uIoc 0 d) : ‖g r ^ 2 - f r ^ 7‖ ≤ Z^2+Y^7 := by
    rw [uIoc_of_le hd] at hr
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_pow]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hz _ (Ioc_subset_Icc_self hr)) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hy _ (Ioc_subset_Icc_self hr)) _)
  simpa only [cost,Real.norm_eq_abs,sub_zero,abs_of_nonneg hd,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

end Switching.Access.Kawski
