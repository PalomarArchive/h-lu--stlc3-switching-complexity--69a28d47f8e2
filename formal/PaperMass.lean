module
public import MCSSStatementBase

public import DensityHolder

@[expose] public section

/-! Equal-mass subdivisions on any subinterval of the scaled active
time domain. Density is continuous and strictly positive on [0,1]. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f : ℝ → ℝ} {w : ℕ → ℝ} {a b x y s L K m : ℝ} {n j q : ℕ}


def mass (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem density_floor (h : Density f) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) h.cont
  exact ⟨f t,h.pos _ ht,fun _ hx => hm hx⟩

theorem mass_cont (h : Density f) : ContinuousOn (mass f) (Icc 0 1) := by
  have hi : IntegrableOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact h.cont.integrableOn_Icc
  simpa only [uIcc_of_le zero_le_one] using! intervalIntegral.continuousOn_primitive_interval hi

theorem mass_mean (h : Density f) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ Ioo a b, mass f b - mass f a = f t*(b-a) := by
  refine mvt hab ((mass_cont h).mono (Icc_subset_Icc ha hb)) ?_
  intro t ht
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  have hi := (h.cont.mono (Icc_subset_Icc le_rfl ht'.2.le)).intervalIntegrable_of_Icc
    (μ := volume) ht'.1.le
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((h.cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht')
    (h.cont.continuousAt (Icc_mem_nhds ht'.1 ht'.2))

theorem mass_mono (h : Density f) : StrictMonoOn (mass f) (Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨t,ht,he⟩ := mass_mean h ha.1 hb.2 hab
  rw [← sub_pos,he]
  exact mul_pos (h.pos _ ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩) (sub_pos.mpr hab)

@[simp] theorem mass_zero (f : ℝ → ℝ) : mass f 0 = 0 := by simp [mass]
theorem mass_one (h : Density f) : mass f 1 = 1 := h.mass

structure Grid (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : 0 < n
  lower : 0 ≤ a
  upper : b ≤ 1
  width : a < b
  first : w 0 = a
  last : w n = b
  in_arc : ∀ j, j ≤ n → w j ∈ Icc a b
  ordered : ∀ j, j < n → w j < w (j+1)
  equal_mass : ∀ j, j < n → mass f (w (j+1))-mass f (w j) = (mass f b-mass f a)/n

theorem grid_exists (h : Density f) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hn : 0 < n) : ∃ w, Grid f a b n w := by
  have hi := Icc_subset_Icc ha hb
  have hc := (mass_cont h).mono hi
  have hm := (mass_mono h).mono hi
  have he : mass f a < mass f b := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  let D := (mass f b-mass f a)/n
  have hD : 0 < D := div_pos (sub_pos.mpr he) (by positivity)
  have hₙ : mass f a + n*D = mass f b := by
    unfold D
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    ring
  have hx (j : ℕ) : ∃ x, j ≤ n → x ∈ Icc a b ∧ mass f x = mass f a + j*D := by
    by_cases hj : j ≤ n
    · have h₁ : mass f a + j*D ∈ Icc (mass f a) (mass f b) := by
        refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
        calc
          _ ≤ mass f a + n*D := by gcongr
          _ = _ := hₙ
      obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hab.le hc h₁
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    exact ⟨a,fun h => False.elim (hj h)⟩
  choose w hw using hx
  refine ⟨w,hn,ha,hb,hab,?_,?_,fun j hj => (hw j hj).1,?_,?_⟩
  · apply hm.injOn (hw _ (Nat.zero_le _)).1 (left_mem_Icc.mpr hab.le)
    simp [(hw _ (Nat.zero_le _)).2]
  · exact hm.injOn (hw _ le_rfl).1 (right_mem_Icc.mpr hab.le) ((hw _ le_rfl).2.trans hₙ)
  · intro j hj
    apply (hm.lt_iff_lt (hw j hj.le).1 (hw (j+1) hj).1).mp
    rw [(hw j hj.le).2,(hw (j+1) hj).2,Nat.cast_add,Nat.cast_one]
    linarith
  intro j hj
  change _ = D
  rw [(hw j hj.le).2,(hw (j+1) hj).2,Nat.cast_add,Nat.cast_one]
  ring

end Switching.Two.Paper
