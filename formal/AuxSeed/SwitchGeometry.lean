module

public import AuxSeed.SwitchFlows
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Euclidean balls in the paper's original coordinates. The product norm
is used for intermediate estimates only. The value zero is included before
taking the supremum, also for a set with empty interior at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ProofSeedSwitching
open Set Filter Metric
open scoped Topology

def euclidean (r : ℝ) : Set State :=
  {q | q.1^2+q.2.1^2+q.2.2^2 < r^2}

def radii (S : Set State) : Set ℝ := {r | r = 0 ∨ (0 < r ∧ euclidean r ⊆ S)}
def inradius (S : Set State) := sSup (radii S)

variable {S W : Set State} {r z D : ℝ} {q : State}

theorem euclidean_nhds (hr : 0 < r) : euclidean r ∈ 𝓝 (0:State) := by
  have hc : Continuous (fun q : State => q.1^2+q.2.1^2+q.2.2^2) := by fun_prop
  exact hc.continuousAt (x := 0) (gt_mem_nhds
    (show (0:State).1^2+(0:State).2.1^2+(0:State).2.2^2 < r^2 by simpa using sq_pos_of_pos hr))

theorem euclidean_box (hr : 0 < r) (hq : q ∈ euclidean r) : ‖q‖ ≤ r := by
  have h : q.1^2+q.2.1^2+q.2.2^2 < r^2 := hq
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  have habs (x : ℝ) (hx : x^2 ≤ r^2) : |x| ≤ r :=
    (pow_le_pow_iff_left₀ (abs_nonneg x) hr.le (by decide : 2 ≠ 0)).mp ((sq_abs x).le.trans hx)
  exact max_le (habs _ (by linarith [sq_nonneg q.2.1,sq_nonneg q.2.2]))
    (max_le (habs _ (by linarith [sq_nonneg q.1,sq_nonneg q.2.2]))
      (habs _ (by linarith [sq_nonneg q.1,sq_nonneg q.2.1])))

theorem ball_interior (hr : 0 < r) (h : euclidean r ⊆ S) :
    (0:State) ∈ interior S :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (euclidean_nhds hr) h)

theorem interior_ball (h : (0:State) ∈ interior S) :
    ∃ r : ℝ, 0 < r ∧ euclidean r ⊆ S := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  exact ⟨r,hr,fun _ hq => hb (mem_closedBall_zero_iff.mpr (euclidean_box hr hq))⟩

theorem axis_mem (hz : z < 0) (hz' : -z < r) : ((0,0,z):State) ∈ euclidean r := by
  change (0:ℝ)^2+0^2+z^2 < r^2
  nlinarith

theorem interior_axis (h : (0:State) ∈ interior S) :
    ∃ z : ℝ, z < 0 ∧ (0,0,z) ∈ S := by
  obtain ⟨r,hr,hb⟩ := interior_ball h
  exact ⟨-r/2,by linarith,hb (axis_mem (by linarith) (by linarith))⟩

theorem zero_radius (S : Set State) : (0:ℝ) ∈ radii S := Or.inl rfl

theorem radius_upper (hd : 0 ≤ D) (h : ∀ z : ℝ, z < 0 → (0,0,z) ∈ S → -z ≤ D) :
    D ∈ upperBounds (radii S) := by
  rintro r (rfl|⟨hr,hb⟩)
  · exact hd
  by_contra! h'
  have hz : -(r+D)/2 < 0 := by linarith
  have hh := h _ hz (hb (axis_mem hz (by linarith)))
  linarith

theorem inradius_upper (hd : D ∈ upperBounds (radii S)) : inradius S ≤ D :=
  csSup_le ⟨0,zero_radius _⟩ hd

theorem inradius_ge (hd : BddAbove (radii S)) (hr : 0 < r) (h : euclidean r ⊆ S) :
    r ≤ inradius S := le_csSup hd (show r ∈ radii S from Or.inr ⟨hr,h⟩)

theorem inradius_nonneg (hd : BddAbove (radii S)) : 0 ≤ inradius S :=
  le_csSup hd (zero_radius S)

theorem inradius_mono (hd : BddAbove (radii S)) (h : W ⊆ S) :
    BddAbove (radii W) ∧ inradius W ≤ inradius S := by
  have hx : radii W ⊆ radii S := by
    rintro t (ht|⟨ht,hs⟩)
    · exact Or.inl ht
    exact Or.inr ⟨ht,hs.trans h⟩
  exact ⟨hd.mono hx,csSup_le_csSup hd ⟨0,zero_radius _⟩ hx⟩

theorem inradius_pos (hd : BddAbove (radii S)) :
    0 < inradius S ↔ (0:State) ∈ interior S := by
  constructor
  · intro hh
    by_contra hn
    apply hh.not_ge (inradius_upper ?_)
    rintro r (rfl|⟨hr,hb⟩)
    · exact le_rfl
    exact (hn (ball_interior hr hb)).elim
  intro hi
  obtain ⟨r,hr,hb⟩ := interior_ball hi
  exact hr.trans_le (inradius_ge hd hr hb)

end ProofSeedSwitching
