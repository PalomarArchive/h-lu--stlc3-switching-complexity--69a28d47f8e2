module
public import MCSSStatementBase

public import SharpIntegral

@[expose] public section

/-! Chain-rule bounds for primitive functions along arbitrary finite words. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}

open MeasureTheory
variable {f g : State → ℝ} {φ ψ χ : ℝ → State → ℝ} {P : State → Prop}


structure Along (F : Pair) (f : State → ℝ) (d : ℝ → State → ℝ) : Prop where
  cont : Continuous f
  diff : ∀ {u : ℝ} {a b : State} (v : Leg F u a b), ∀ t ∈ Ioo 0 v.h,
    HasDerivAt (fun s => f (v.g s)) (d u (v.g t)) t

theorem along_x : Along F (fun q => q.1) (fun u q => (act F u q).1) :=
  ⟨continuous_fst,fun v => v.dx⟩
theorem along_e : Along F (fun q => q.2.1) (fun u q => (act F u q).2.1) :=
  ⟨by fun_prop,fun v => v.dy⟩
theorem along_w : Along F (fun q => q.2.2) (fun u q => (act F u q).2.2) :=
  ⟨by fun_prop,fun v => v.dz⟩
theorem along_const (r : ℝ) : Along F (fun _ => r) (fun _ _ => 0) :=
  ⟨continuous_const,fun _ t _ => hasDerivAt_const t r⟩
theorem Along.comp (h : Along F f φ) {A d : ℝ → ℝ} (hf : ∀ x, HasDerivAt A (d x) x) :
    Along F (fun q => A (f q)) (fun u q => d (f q)*φ u q) :=
  ⟨(continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).comp h.cont,
    fun v t ht => (hf _).comp t (h.diff v t ht)⟩

theorem Along.below (h : Along F f φ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (ψ u))
    (hb : w.On (fun q => ∀ u, C u → ψ u q ≤ φ u q)) :
    w.total ψ ≤ f b-f a := by
  induction w with
  | nil => simp [Trip.total]
  | @cons a b c u hu v w ih =>
    rw [Trip.On] at hb
    have he := integrate_below v.pos.le (h.cont.comp_continuousOn v.cont)
      (d := fun t => φ u (v.g t)) (h.diff v)
      ((hc u).comp_continuousOn v.cont)
      (fun _ ht => hb.1 _ (Ioo_subset_Icc_self ht) _ hu)
    simp only [Function.comp_apply,v.finish,v.start] at he
    rw [Trip.total]
    exact (add_le_add he (ih hb.2)).trans (by linarith)

theorem Along.above (h : Along F f φ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (ψ u))
    (hb : w.On (fun q => ∀ u, C u → φ u q ≤ ψ u q)) :
    f b-f a ≤ w.total ψ := by
  induction w with
  | nil => simp [Trip.total]
  | @cons a b c u hu v w ih =>
    rw [Trip.On] at hb
    have he := integrate_above v.pos.le (h.cont.comp_continuousOn v.cont)
      (d := fun t => φ u (v.g t)) (h.diff v)
      ((hc u).comp_continuousOn v.cont)
      (fun _ ht => hb.1 _ (Ioo_subset_Icc_self ht) _ hu)
    simp only [Function.comp_apply,v.finish,v.start] at he
    rw [Trip.total]
    exact le_trans (by ring_nf; exact le_rfl : f c-f a ≤ f b-f a+(f c-f b))
      (add_le_add he (ih hb.2))

theorem Along.twosided (hf : Along F f φ) (hg : Along F g ψ) (v : Leg F u a b)
    (hc : Continuous (χ u))
    (hb : v.On (fun q => φ u q ≤ χ u q ∧ -χ u q ≤ ψ u q)) :
    v.On (fun q => f q-f a+(g q-g b) ≤ v.integral (χ u)) := by
  intro t ht
  have h₁ : Icc 0 t ⊆ Icc 0 v.h := Icc_subset_Icc_right ht.2
  have h₂ : Icc t v.h ⊆ Icc 0 v.h := Icc_subset_Icc_left ht.1
  have hh := hc.comp_continuousOn v.cont
  have hL := integrate_above ht.1 ((hf.cont.comp_continuousOn v.cont).mono h₁)
    (d := fun t => φ u (v.g t)) (fun r hr => hf.diff v r (Ioo_subset_Ioo_right ht.2 hr))
    (hh.mono h₁) (fun _ hr => (hb _ (h₁ (Ioo_subset_Icc_self hr))).1)
  have hR := integrate_below ht.2 ((hg.cont.comp_continuousOn v.cont).mono h₂)
    (d := fun t => ψ u (v.g t)) (fun r hr => hg.diff v r (Ioo_subset_Ioo_left ht.1 hr))
    (hh.mono h₂).neg (fun _ hr => (hb _ (h₂ (Ioo_subset_Icc_self hr))).2)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((hh.mono h₁).intervalIntegrable_of_Icc ht.1 (μ := volume))
    ((hh.mono h₂).intervalIntegrable_of_Icc ht.2)
  simp only [Function.comp_apply,Pi.neg_apply,v.start,v.finish,intervalIntegral.integral_neg]
    at hL hR hsum
  unfold Leg.integral
  linarith only [hL,hR,hsum]

theorem Along.split (hf : Along F f φ) (hg : Along F g ψ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (χ u))
    (hb : w.On (fun q => ∀ u, C u → φ u q ≤ χ u q ∧ -χ u q ≤ ψ u q)) :
    w.On (fun q => f q-f a+(g q-g b) ≤ w.total χ) := by
  induction w with
  | nil => simp [Trip.On,Trip.total]
  | @cons a b c u hu v w ih =>
    rw [Trip.On] at hb
    have h₁ := hf.twosided hg v (hc u) (hb.1.imp (fun _ h => h _ hu))
    have h₂ := ih hb.2
    rw [Trip.On,Trip.total]
    exact ⟨h₁.imp (fun _ h => by linarith only [h,h₂.left]),
      h₂.imp (fun _ h => by linarith only [h,h₁.right])⟩

theorem Along.peak (hf : Along F f φ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (χ u))
    (hb : w.On (fun q => ∀ u, C u → |φ u q| ≤ χ u q)) :
    w.On (fun q => 2*f q-f a-f b ≤ w.total χ) :=
  (hf.split hf w hc (hb.imp (fun _ h u hu =>
    (abs_le.mp (h u hu)).symm))).imp (fun _ h => by linarith only [h])

theorem Along.error (hf : Along F f φ) (w : Trip F C a b)
    (hc : ∀ u, Continuous (χ u)) (hd : ∀ u, Continuous (ψ u))
    (hb : w.On (fun q => ∀ u, C u → |φ u q-ψ u q| ≤ χ u q)) :
    |f b-f a-w.total ψ| ≤ w.total χ := by
  have h₁ := hf.below w (ψ := fun u q => ψ u q-χ u q) (fun u => (hd u).sub (hc u))
    (hb.imp (fun _ h u hu => by linarith only [(abs_le.mp (h u hu)).1]))
  have h₂ := hf.above w (ψ := fun u q => ψ u q+χ u q) (fun u => (hd u).add (hc u))
    (hb.imp (fun _ h u hu => by linarith only [(abs_le.mp (h u hu)).2]))
  rw [w.total_sub hd hc] at h₁
  rw [w.total_add hd hc] at h₂
  rw [abs_le]; constructor <;> linarith only [h₁,h₂]

end Switching.Two
