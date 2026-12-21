module
public import MCSSStatementBase

public import LowShort
public import PhysicalModes

@[expose] public section

/-! The displacement on a closed subinterval with two frozen
velocities. The weights are nonnegative and add to the cell length.
The same estimate will be used for measurable inputs and finite words. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

def avg (p : ℝ) (u v : E) := (1-p) • u + p • v

def mix (V : Fields Bool E) (j : Physical.Weight) (z : E) :=
  avg j.val (V false z) (V true z)

theorem avg_bound {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (u v U W : E)
    (hu : ‖u-U‖ ≤ M) (hv : ‖v-W‖ ≤ M) :
    ‖avg p u v - avg p U W‖ ≤ M := by
  have he : avg p u v - avg p U W = (1-p) • (u-U) + p • (v-W) := by
    simp only [avg,smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.1,Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left hv hp.1]

def Cell (V : Fields Bool E) (x : ℝ → E) (a b : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = b-a ∧
    ∀ (A B : E) (D : ℝ), (∀ c ∈ Icc a b, ‖V false (x c)-A‖ ≤ D ∧ ‖V true (x c)-B‖ ≤ D) →
      ‖x b-x a-(u • A+v • B)‖ ≤ D*(b-a)

structure Run (V : Fields Bool E) (x : ℝ → E) (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  cont : ContinuousOn x (Icc 0 S)
  cells : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → Cell V x a b

lemma Cell.zero (V : Fields Bool E) (x : ℝ → E) (a : ℝ) : Cell V x a a :=
  ⟨0,0,le_rfl,le_rfl,by simp,by simp⟩

lemma Cell.join (h : Cell V x a s) (h' : Cell V x s b) (ha : a ≤ s) (hb : s ≤ b) :
    Cell V x a b := by
  obtain ⟨u,v,hu,hv,he,hh⟩ := h
  obtain ⟨w,y,hw,hy,he',hh'⟩ := h'
  refine ⟨u+w,v+y,add_nonneg hu hw,add_nonneg hv hy,by linarith,?_⟩
  intro A B D hd
  have hl := hh A B D fun c hc => hd c (Icc_subset_Icc_right hb hc)
  have hr := hh' A B D fun c hc => hd c (Icc_subset_Icc_left ha hc)
  have eq : x b-x a-((u+w) • A+(v+y) • B) =
      (x s-x a-(u • A+v • B))+(x b-x s-(w • A+y • B)) := by
    simp only [add_smul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  linarith only [hl,hr]

lemma sub_linear {f d : ℝ → E} {D : ℝ} (H : E) (hab : a ≤ b)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (d u) (Icc a b) u)
    (hb : ∀ u ∈ Icc a b, ‖d u-H‖ ≤ D) :
    ‖f b-f a-(b-a) • H‖ ≤ D*(b-a) := by
  have hd (u) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun t => f t - t • H) (d u-H) (Icc a b) u := by
    simpa only [one_smul] using (hf u hu).fun_sub
      ((hasDerivAt_id' u).smul_const H).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun u hu => hb _ (Ico_subset_Icc_self hu)) _ (right_mem_Icc.mpr hab)
  rwa [show f b-f a-(b-a) • H = (f b - b • H)-(f a - a • H) by rw [sub_smul]; abel]

theorem arc_run (V : Fields Bool E) (j : Physical.Weight) (l : Low.Arc (mix V j) p q) :
    Run V l.g l.h := by
  refine ⟨l.pos.le,l.cont,?_⟩
  intro a b ha hab hb
  have hi := Icc_subset_Icc ha hb
  have hu := sub_nonneg.mpr j.property.2
  have hv := j.property.1
  have ht := sub_nonneg.mpr hab
  refine ⟨(b-a)*(1-j.val),(b-a)*j.val,mul_nonneg ht hu,mul_nonneg ht hv,by ring,?_⟩
  intro A B D hd
  rw [mul_smul,mul_smul,← smul_add]
  exact sub_linear _ hab (fun u h => (l.ode u (hi h)).mono hi)
    fun u h => avg_bound j.property _ _ _ _ (hd _ h).1 (hd _ h).2

end Switching.Relax
