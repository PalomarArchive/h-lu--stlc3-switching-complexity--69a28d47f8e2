module
public import MCSSStatementBase

public import PhysicalModes

@[expose] public section

/-! The two alphabets as distinct types of lists. Relabelling preserves
all durations and trajectories on the nose. An actual change is preserved
by an injective relabelling, with no inserted pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι κ : Type} {V : ι → State → State} {W : κ → State → State}
    {F : Pair} {a b c : State} {T γ σ R C D x y z r h : ℝ} {N p P k : ℕ}
    {w : List (ι × ℝ)} {v : List (Weight × ℝ)}

def relabel (f : ι → κ) (w : List (ι × ℝ)) :=
  w.map (fun q => (f q.1,q.2))

@[simp] theorem relabel_len (f : ι → κ) (w : List (ι × ℝ)) :
    (relabel f w).length = w.length := List.length_map _

@[simp] theorem relabel_ne (f : ι → κ) : relabel f w ≠ [] ↔ w ≠ [] := by simp [relabel]

@[simp] theorem relabel_time (f : ι → κ) (w : List (ι × ℝ)) :
    duration (relabel f w) = duration w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨j,s⟩ := d
    simp only [relabel,List.map_cons,duration] at ih ⊢
    rw [ih]

theorem relabel_path {f : ι → κ} (hs : ∀ i, W (f i) = V i) :
    Path W (relabel f w) a b ↔ Path V w a b := by
  induction w generalizing a with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨j,s⟩ := d
    simp only [relabel,List.map_cons,Path,hs] at ih ⊢
    simp only [ih]

theorem relabel_changes [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hi : Function.Injective f) (w : List (ι × ℝ)) :
    changes (relabel f w) = changes w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨j,s⟩ := d
    cases w with
    | nil => rfl
    | cons d w =>
      obtain ⟨l,t⟩ := d
      simp only [relabel,List.map_cons] at ih ⊢
      rw [changes,changes,ih]
      simp only [hi.eq_iff]

def edge : Bool → Weight
  | false => ⟨0,le_rfl,zero_le_one⟩
  | true => ⟨1,zero_le_one,le_rfl⟩

theorem edge_inj : Function.Injective edge := by
  intro i j h
  cases i <;> cases j <;> first | rfl | norm_num [edge] at h

@[simp] theorem edge_act (F : Pair) (i : Bool) : blend F (edge i) = F i := by
  funext q
  cases i <;> simp [blend,edge]

def pure (v : List (Weight × ℝ)) := ∀ q ∈ v, q.1.val = 0 ∨ q.1.val = 1

theorem pure_iff : pure v ↔ ∃ w, v = relabel edge w := by
  constructor
  · intro h
    induction v with
    | nil => exact ⟨[],rfl⟩
    | cons d v ih =>
      obtain ⟨p,s⟩ := d
      rw [pure,List.forall_mem_cons] at h
      obtain ⟨w,rfl⟩ := ih h.2
      obtain ⟨i,rfl⟩ : ∃ i, p = edge i := by
        rcases h.1 with h|h
        · exact ⟨false,Subtype.ext h⟩
        exact ⟨true,Subtype.ext h⟩
      exact ⟨(i,s)::w,rfl⟩
  rintro ⟨w,rfl⟩ q hq
  obtain ⟨⟨i,s⟩,_,rfl⟩ := List.mem_map.mp hq
  cases i <;> simp [edge]

theorem binary_iff :
    a ∈ reach F T N ↔ ∃ v, v ≠ [] ∧ changes v ≤ N ∧ duration v < T ∧
      Path (blend F) v 0 a ∧ pure v := by
  constructor
  · rintro ⟨w,hne,hc,ht,hp⟩
    exact ⟨relabel edge w,(relabel_ne edge).mpr hne,(relabel_changes edge_inj w).trans_le hc,
      (relabel_time edge w).trans_lt ht,(relabel_path (edge_act F)).mpr hp,
      pure_iff.mpr ⟨w,rfl⟩⟩
  rintro ⟨v,hne,hc,ht,hp,h⟩
  obtain ⟨w,rfl⟩ := pure_iff.mp h
  exact ⟨w,(relabel_ne edge).mp hne,(relabel_changes edge_inj w).symm.trans_le hc,
    (relabel_time edge w).symm.trans_lt ht,(relabel_path (edge_act F)).mp hp⟩

theorem binary_subset (F : Pair) (T : ℝ) (N : ℕ) :
    reach F T N ⊆ reach (blend F) T N := by
  intro a ha
  obtain ⟨v,hne,hc,ht,hp,_⟩ := binary_iff.mp ha
  exact ⟨v,hne,hc,ht,hp⟩

theorem uses_interior (ha : a ∉ reach F T N) (hne : v ≠ []) (hc : changes v ≤ N)
    (ht : duration v < T) (hp : Path (blend F) v 0 a) :
    ∃ q ∈ v, 0 < q.1.val ∧ q.1.val < 1 := by
  by_contra! h
  apply ha
  refine binary_iff.mpr ⟨v,hne,hc,ht,hp,?_⟩
  intro q hq
  rcases q.1.property.1.eq_or_lt with h₀|h₀
  · exact Or.inl h₀.symm
  exact Or.inr (le_antisymm q.1.property.2 (h q hq h₀))

end Switching.Physical
