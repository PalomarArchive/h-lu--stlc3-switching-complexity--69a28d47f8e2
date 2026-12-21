import PhysicalBands

/-! Finite switches or no fixed bound. Both reachability sets use finite
nonempty words. The extended minimum and supremum also apply to sets
with no successful budget or with unbounded radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {F : Pair} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}

def successful (V : ι → State → State) (T : ℝ) : Set ℕ :=
  {N | (0:State) ∈ interior (reach V T N)}

def minBudget (V : ι → State → State) (T : ℝ) : WithTop ℕ :=
  sInf ((fun N : ℕ => (N : WithTop ℕ)) '' successful V T)

theorem minBudget_finite (h : (successful V T).Nonempty) :
    minBudget V T = (minimum V T : WithTop ℕ) := by
  have hm : IsLeast (successful V T) (minimum V T) :=
    ⟨Nat.sInf_mem h,fun _ h' => Nat.sInf_le h'⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨_,hm.1,rfl⟩,?_⟩
  rintro x ⟨i,hi,rfl⟩
  exact WithTop.coe_le_coe.mpr (hm.2 hi)

theorem minBudget_top : minBudget V T = ⊤ ↔ ∀ N, (0:State) ∉ interior (reach V T N) := by
  constructor
  · intro ht N hn
    rw [minBudget_finite ⟨N,hn⟩] at ht
    exact (WithTop.coe_lt_top _).ne ht
  intro h
  have he : successful V T = ∅ := Set.eq_empty_of_forall_notMem h
  simp [minBudget,he]

theorem minBudget_le (N : ℕ) :
    minBudget V T ≤ (N : WithTop ℕ) ↔ (0:State) ∈ interior (reach V T N) := by
  by_cases he : (successful V T).Nonempty
  · rw [minBudget_finite he]
    norm_cast
    constructor
    · intro h
      have hm : reach V T (minimum V T) ⊆ reach V T N := by
        rintro q ⟨w,hw,hc,ht,hp⟩
        exact ⟨w,hw,hc.trans h,ht,hp⟩
      exact interior_mono hm (Nat.sInf_mem he)
    exact fun hn => Nat.sInf_le (s := successful V T) hn
  have hm : minBudget V T = ⊤ := minBudget_top.mpr fun i hi => he ⟨i,hi⟩
  exact ⟨fun h => False.elim ((WithTop.coe_lt_top N).not_ge (hm ▸ h)),
    fun h => False.elim (he ⟨N,h⟩)⟩

theorem Genuine.minBudget_eq (h : Genuine V) (hT : 0 < T) :
    minBudget V T = (minimum V T : WithTop ℕ) :=
  minBudget_finite ⟨_,(least h hT).1⟩

theorem minBudget_pc (F : Pair) (T : ℝ) : minBudget (blend F) T ≤ minBudget F T := by
  apply sInf_le_sInf
  apply Set.image_mono
  exact fun N hn => interior_mono (binary_subset F T N) hn

theorem all_changes (V : ι → State → State) (T : ℝ) :
    all V T = ⋃ N : ℕ, reach V T N := by
  apply Set.Subset.antisymm
  · apply iUnion_subset
    rintro N q ⟨w,hw,_,ht,hp⟩
    exact mem_iUnion.mpr ⟨changes w,w,hw,le_rfl,ht,hp⟩
  apply iUnion_subset
  rintro N q ⟨w,hw,_,ht,hp⟩
  exact mem_iUnion.mpr ⟨w.length,w,hw,by omega,ht,hp⟩

def allowed (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) : Set State :=
  WithTop.recTopCoe (all V T) (reach V T) m

@[simp] theorem allowed_nat (m : ℕ) : allowed V T (m : WithTop ℕ) = reach V T m := rfl
@[simp] theorem allowed_top : allowed V T ⊤ = all V T := rfl

theorem allowed_sub (m : WithTop ℕ) : allowed V T m ⊆ all V T := by
  induction m using WithTop.recTopCoe with
  | top => exact Subset.rfl
  | coe m => rw [all_changes]; exact subset_iUnion (reach V T) m

theorem allowed_pc (F : Pair) (T : ℝ) (m : WithTop ℕ) :
    allowed F T m ⊆ allowed (blend F) T m := by
  induction m using WithTop.recTopCoe with
  | top =>
    rw [allowed_top,allowed_top,all_changes,all_changes]
    exact iUnion_mono (binary_subset F T)
  | coe m => exact binary_subset F T m

def realRadius (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) :=
  inradius (allowed V T m)

def ballRadius (V : ι → State → State) (T : ℝ) (m : WithTop ℕ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' radii (allowed V T m))

theorem ballRadius_pc (F : Pair) (T : ℝ) (m : WithTop ℕ) :
    ballRadius F T m ≤ ballRadius (blend F) T m := by
  apply sSup_le_sSup
  apply Set.image_mono
  rintro r (hr|⟨hr,hb⟩)
  · exact Or.inl hr
  exact Or.inr ⟨hr,hb.trans (allowed_pc F T m)⟩

theorem ballRadius_real (m : WithTop ℕ) (hb : BddAbove (radii (all V T))) :
    ballRadius V T m = ENNReal.ofReal (realRadius V T m) := by
  have hd := (inradius_mono hb (allowed_sub m)).1
  refine le_antisymm (sSup_le ?_) (le_sSup ?_)
  · rintro x ⟨r,hr,rfl⟩
    exact ENNReal.ofReal_le_ofReal (le_csSup hd hr)
  refine ⟨_,?_,rfl⟩
  rcases (inradius_nonneg hd).eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr ⟨he,supremal_ball hd⟩

theorem Law.locally_bounded (h : Law V γ P p R C) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), BddAbove (radii (all V T)) := by
  filter_upwards [h.unrestricted.eventually_const_lt h.constants.1] with T hT
  by_contra hb
  simp [fullRadius,inradius,Real.sSup_of_not_bddAbove hb] at hT

end Switching.Physical
