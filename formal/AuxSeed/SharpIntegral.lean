module

public import AuxSeed.SharpClose

@[expose] public section

/-! Integration on finite words. All integrals on a leg use its own clock.
Only the control weight enters the active-time integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}

open MeasureTheory
variable {f g : State → ℝ} {φ ψ : ℝ → State → ℝ} {P : State → Prop}


theorem integrate_below {f d g : ℝ → ℝ} (h : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t) (hg : ContinuousOn g (Icc x y))
    (hb : ∀ t ∈ Ioo x y, g t ≤ d t) : (∫ t in x..y, g t) ≤ f y - f x :=
  intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le h hf
    (fun t ht => (hd t ht).hasDerivWithinAt) hg.integrableOn_Icc hb

theorem integrate_above {f d g : ℝ → ℝ} (h : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t) (hg : ContinuousOn g (Icc x y))
    (hb : ∀ t ∈ Ioo x y, d t ≤ g t) : f y - f x ≤ ∫ t in x..y, g t :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le h hf
    (fun t ht => (hd t ht).hasDerivWithinAt) hg.integrableOn_Icc hb

theorem integrate_abs {f d g : ℝ → ℝ} (h : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t) (hg : ContinuousOn g (Icc x y))
    (hb : ∀ t ∈ Ioo x y, |d t| ≤ g t) : |f y - f x| ≤ ∫ t in x..y, g t := by
  have h₁ := integrate_below h hf hd hg.neg (fun t ht => (abs_le.mp (hb t ht)).1)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at h₁
  exact abs_le.mpr ⟨h₁,integrate_above h hf hd hg (fun t ht => (abs_le.mp (hb t ht)).2)⟩

namespace Leg
variable (v : Leg F u a b)
def integral (f : State → ℝ) : ℝ := ∫ s in 0..v.h, f (v.g s)

theorem integrable (hf : Continuous f) :
    IntervalIntegrable (fun t => f (v.g t)) volume 0 v.h :=
  (hf.comp_continuousOn v.cont).intervalIntegrable_of_Icc v.pos.le

theorem integral_nonneg (h : v.On (fun q => 0 ≤ f q)) : 0 ≤ v.integral f :=
  intervalIntegral.integral_nonneg v.pos.le h

theorem integral_mono (hf : Continuous f) (hg : Continuous g)
    (h : v.On (fun q => f q ≤ g q)) : v.integral f ≤ v.integral g :=
  intervalIntegral.integral_mono_on v.pos.le (v.integrable hf) (v.integrable hg) h

theorem integral_const (r : ℝ) : v.integral (fun _ => r) = v.h*r := by
  simp [integral]

theorem integral_mul (r : ℝ) (f : State → ℝ) :
    v.integral (fun q => r*f q) = r*v.integral f :=
  intervalIntegral.integral_const_mul _ _

theorem integral_add (hf : Continuous f) (hg : Continuous g) :
    v.integral (fun q => f q+g q) = v.integral f+v.integral g :=
  intervalIntegral.integral_add (v.integrable hf) (v.integrable hg)

theorem integral_sub (hf : Continuous f) (hg : Continuous g) :
    v.integral (fun q => f q-g q) = v.integral f-v.integral g :=
  intervalIntegral.integral_sub (v.integrable hf) (v.integrable hg)

theorem integral_le {r : ℝ} (hf : Continuous f) (h : v.On (fun q => f q ≤ r)) :
    v.integral f ≤ v.h*r :=
  (v.integral_mono hf continuous_const h).trans (v.integral_const r).le

theorem integral_ge {r : ℝ} (hf : Continuous f) (h : v.On (fun q => r ≤ f q)) :
    v.h*r ≤ v.integral f :=
  (v.integral_const r).symm.le.trans (v.integral_mono continuous_const hf h)
end Leg

namespace Trip
def total : {a b : State} → Trip F C a b → (ℝ → State → ℝ) → ℝ
  | _, _, .nil _, _ => 0
  | _, _, .cons (u := u) _ v w, φ => v.integral (φ u)+w.total φ

def active (w : Trip F C a b) (f : State → ℝ) := w.total (fun u q => wt u*f q)

variable (w : Trip F C a b)
theorem active_cons (hu : C u) (v : Leg F u a b) (w : Trip F C b c) (f : State → ℝ) :
    (cons hu v w).active f = wt u*v.integral f+w.active f := by
  rw [active,total,Leg.integral_mul]; rfl

@[simp] theorem append_total (v : Trip F C b c) (φ : ℝ → State → ℝ) :
    (w.append v).total φ = w.total φ+v.total φ := by
  induction w with
  | nil => simp [append,total]
  | cons _ _ _ ih => simp only [append,total,ih,add_assoc]

@[simp] theorem append_active (v : Trip F C b c) (f : State → ℝ) :
    (w.append v).active f = w.active f+v.active f := by simp [active]

theorem total_nonneg (h : w.On (fun q => ∀ u, C u → 0 ≤ φ u q)) : 0 ≤ w.total φ := by
  induction w with
  | nil => exact le_rfl
  | cons hu v _ ih =>
    rw [On] at h
    exact add_nonneg (v.integral_nonneg (fun _ ht => h.1 _ ht _ hu)) (ih h.2)

theorem active_nonneg (hc : ∀ {u}, C u → PC u) (h : w.On (fun q => 0 ≤ f q)) :
    0 ≤ w.active f :=
  w.total_nonneg (h.imp fun _ hq _ hu => mul_nonneg (wt_mem (hc hu)).1 hq)

theorem total_const (r : ℝ) : w.total (fun _ _ => r) = w.time*r := by
  induction w with
  | nil => simp [total,time]
  | cons _ _ _ ih => rw [total,Leg.integral_const,ih,time,add_mul]

theorem total_mul (r : ℝ) (φ : ℝ → State → ℝ) :
    w.total (fun u q => r*φ u q) = r*w.total φ := by
  induction w with
  | nil => simp [total]
  | cons _ _ _ ih => rw [total,Leg.integral_mul,ih,total,mul_add]

theorem total_add (hf : ∀ u, Continuous (φ u)) (hg : ∀ u, Continuous (ψ u)) :
    w.total (fun u q => φ u q+ψ u q) = w.total φ+w.total ψ := by
  induction w with
  | nil => simp [total]
  | cons _ _ _ ih => rw [total,Leg.integral_add _ (hf _) (hg _),ih,total,total]; ring

theorem total_sub (hf : ∀ u, Continuous (φ u)) (hg : ∀ u, Continuous (ψ u)) :
    w.total (fun u q => φ u q-ψ u q) = w.total φ-w.total ψ := by
  induction w with
  | nil => simp [total]
  | cons _ _ _ ih => rw [total,Leg.integral_sub _ (hf _) (hg _),ih,total,total]; ring

theorem total_mono (hf : ∀ u, Continuous (φ u)) (hg : ∀ u, Continuous (ψ u))
    (h : w.On (fun q => ∀ u, C u → φ u q ≤ ψ u q)) : w.total φ ≤ w.total ψ := by
  induction w with
  | nil => exact le_rfl
  | cons hu v _ ih =>
    rw [On] at h
    exact add_le_add (v.integral_mono (hf _) (hg _) (fun _ ht => h.1 _ ht _ hu)) (ih h.2)

theorem active_mono (hc : ∀ {u}, C u → PC u) (hf : Continuous f) (hg : Continuous g)
    (h : w.On (fun q => f q ≤ g q)) : w.active f ≤ w.active g :=
  w.total_mono (fun _ => continuous_const.mul hf) (fun _ => continuous_const.mul hg)
    (h.imp fun _ hq _ hu => mul_le_mul_of_nonneg_left hq (wt_mem (hc hu)).1)

theorem active_const (J : Shape F k) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (r : ℝ) :
    w.active (fun _ => r) = (w.time+b.1-a.1)/2*r := by
  induction w with
  | nil => simp [active,total,time]
  | cons hu v _ ih =>
    rw [On] at hs
    rw [active_cons,Leg.integral_const,ih hs.2,time,J.ray_end (hc hu) hs.1]
    unfold wt
    ring

theorem active_mul (r : ℝ) (f : State → ℝ) :
    w.active (fun q => r*f q) = r*w.active f := by
  induction w with
  | nil => simp [active,total]
  | cons _ _ _ ih => rw [active_cons,Leg.integral_mul,ih,active_cons]; ring

theorem active_add (hf : Continuous f) (hg : Continuous g) :
    w.active (fun q => f q+g q) = w.active f+w.active g := by
  induction w with
  | nil => simp [active,total]
  | cons _ _ _ ih => rw [active_cons,Leg.integral_add _ hf hg,ih,active_cons,active_cons]; ring

theorem active_sub (hf : Continuous f) (hg : Continuous g) :
    w.active (fun q => f q-g q) = w.active f-w.active g := by
  induction w with
  | nil => simp [active,total]
  | cons _ _ _ ih => rw [active_cons,Leg.integral_sub _ hf hg,ih,active_cons,active_cons]; ring

theorem everywhere (w : Trip F C a b) (h : ∀ q, P q) : w.On P := by
  induction w with
  | nil => exact h _
  | cons _ _ _ ih => exact ⟨fun _ _ => h _,ih⟩
end Trip

end ProofSeedSwitching.Two
