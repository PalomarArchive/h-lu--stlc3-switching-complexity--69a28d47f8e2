module
public import MCSSStatementBase

public import LowLine
public import LowSpan

@[expose] public section

/-! Choose a supporting direction and force both signs on its kernel by a small tilt. No assumption about the number or orders of the stationary fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι : Type} {V : Fields ι Plane} {f : Plane → Plane} {i : ι} {T : ℝ}

def Along (f : Plane → Plane) : Prop := (f 0).1 ≠ 0 ∧ (f 0).2 = 0
def Out (f : Plane → Plane) : Prop := 0 < (f 0).1 ∧ (f 0).2 = 0
def Inward (f : Plane → Plane) : Prop := (f 0).1 < 0 ∧ (f 0).2 = 0
def Axis (V : Fields ι Plane) : Prop := (∃ i, Out (V i)) ∧ ∃ i, Inward (V i)

lemma Out.along (h : Out f) : Along f := ⟨h.1.ne',h.2⟩
lemma Inward.along (h : Inward f) : Along f := ⟨h.1.ne,h.2⟩

def flipX : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
def flipY : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma flipX_apply (q : Plane) : flipX q = (-q.1,q.2) := rfl
@[simp] lemma flipY_apply (q : Plane) : flipY q = (q.1,-q.2) := rfl
@[simp] lemma flipX_back (q : Plane) : flipX.symm q = (-q.1,q.2) := rfl
@[simp] lemma flipY_back (q : Plane) : flipY.symm q = (q.1,-q.2) := rfl

@[simp] lemma push_zero (e : Plane ≃L[ℝ] Plane) (i : ι) : push e V i 0 = e (V i 0) := by
  simp [push]

lemma Axis.flip_x (h : Axis V) : Axis (push flipX V) := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  refine ⟨⟨j,?_⟩,i,?_⟩
  · simpa [Out,Inward] using hj
  · simpa [Out,Inward] using hi

lemma Axis.flip_y (h : Axis V) : Axis (push flipY V) := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  refine ⟨⟨i,?_⟩,j,?_⟩
  · simpa [Out,Inward] using hi
  · simpa [Out,Inward] using hj

lemma to_axis (L : Plane →L[ℝ] ℝ) (h : L ≠ 0) :
    ∃ e : Plane ≃L[ℝ] Plane, ∀ q, (e q).2 = L q := by
  let a := L (1,0)
  let b := L (0,1)
  have hL (q : Plane) : L q = q.1*a+q.2*b := by
    have he : q.1 • ((1,0):Plane) + q.2 • ((0,1):Plane) = q := by simp
    simpa only [a,b,map_add,map_smul,smul_eq_mul] using (congrArg L he).symm
  have hn : a^2+b^2 ≠ 0 := by
    intro hz
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact h (ContinuousLinearMap.ext fun x => by simp [hL,ha,hb])
  let e : Plane ≃L[ℝ] Plane :=
    { toFun := fun p => (p.1*b - p.2*a,p.1*a+p.2*b)
      invFun := fun p => ((p.1*b+p.2*a)/(a^2+b^2),(p.2*b-p.1*a)/(a^2+b^2))
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring
      left_inv := by intro p; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by intro p; ext <;> dsimp <;> field_simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e,fun q => (hL q).symm⟩

lemma no_span (h : ¬Spans V) :
    ∃ e : Plane ≃L[ℝ] Plane, ∀ i, 0 ≤ (push e V i 0).2 := by
  unfold Spans at h
  push Not at h
  obtain ⟨L,hn,hL⟩ := h
  obtain ⟨e,he⟩ := to_axis L hn
  exact ⟨e,fun i => by simpa only [push,map_zero,he] using hL i⟩

lemma negative_side [Finite ι] (hV : Regular V) (h : STLC V)
    (hy : ∀ i, 0 ≤ (V i 0).2) : ∃ i, Inward (V i) := by
  by_contra hn
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, V i 0 ≠ 0 →
      0 < (V i 0).2 + t*(V i 0).1 := by
    rw [eventually_all]
    intro i
    rcases (hy i).eq_or_lt with he|he
    · filter_upwards [pos_right] with t ht hi
      have hx : 0 < (V i 0).1 := by
        rcases lt_trichotomy (V i 0).1 0 with h₁|h₁|h₁
        · exact False.elim (hn ⟨i,h₁,he.symm⟩)
        · exact False.elim (hi (Prod.ext h₁ he.symm))
        · exact h₁
      rw [← he,zero_add]
      exact mul_pos ht hx
    have hc : Continuous (fun t : ℝ => (V i 0).2+t*(V i 0).1) := by fun_prop
    exact (small (hc.continuousAt.eventually (lt_mem_nhds (by simpa using he :
      0 < (V i 0).2+(0:ℝ)*(V i 0).1)))).mono fun _ ha _ => ha
  obtain ⟨t,ht⟩ := hv.exists
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ + t • ContinuousLinearMap.fst ℝ ℝ ℝ
  refine h.not_pointed hV L ?_ ht
  intro he
  have hz := DFunLike.congr_fun he (0,1)
  simp [L] at hz

lemma both_horizontal [Finite ι] (hV : Regular V) (h : STLC V)
    (hy : ∀ i, 0 ≤ (V i 0).2) : Axis V := by
  obtain ⟨i,hi⟩ := negative_side (hV.push flipX) (h.push flipX)
    (by simpa using hy)
  exact ⟨⟨i,by simpa [Out,Inward] using hi⟩,negative_side hV h hy⟩

end Switching.Low

