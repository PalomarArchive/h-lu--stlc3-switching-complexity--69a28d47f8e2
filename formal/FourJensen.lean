module
public import MCSSStatementBase

public import FourCapacity

@[expose] public section

/-! Two applications of the cubic Jensen inequality with their
equality conditions. The first is for the amplitudes in each list. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def cubes (l : List ℝ) := (l.map (·^3)).sum
def uniform (l : List ℝ) := ∀ x ∈ l, x = l.sum/(l.length:ℝ)
def live (l : List ℝ) := ∀ x ∈ l, 0 < x

theorem support (hx : 0 < x) (hy : 0 ≤ y) :
    3*y^2*x ≤ x^3+2*y^3 ∧ (3*y^2*x = x^3+2*y^3 ↔ x = y) := by
  have hp : 0 < x+2*y := by positivity
  have he : x^3+2*y^3-3*y^2*x = (x-y)^2*(x+2*y) := by ring
  refine ⟨sub_nonneg.mp (he.ge.trans' (by positivity)),?_⟩
  constructor
  · intro h
    have h₀ : (x-y)^2 = 0 :=
      (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h.symm))).resolve_right hp.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₀)
  rintro rfl; ring

theorem supports {l : List ℝ} (hl : live l) (hy : 0 ≤ y) :
    3*y^2*l.sum ≤ cubes l+2*l.length*y^3 ∧
    (3*y^2*l.sum = cubes l+2*l.length*y^3 ↔ ∀ x ∈ l, x = y) := by
  induction l with
  | nil => simp [cubes]
  | cons x l ih =>
    obtain ⟨hx,h₀⟩ := support (hl x (List.mem_cons_self ..)) hy
    obtain ⟨h₁,h₂⟩ := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
    simp only [show cubes (x::l) = x^3+cubes l by simp [cubes],List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one,List.forall_mem_cons]
    rw [← h₀,← h₂]
    constructor
    · linarith only [hx,h₁]
    constructor
    · intro h
      constructor <;> linarith only [h,hx,h₁]
    · rintro ⟨h,h'⟩
      linarith only [h,h']

theorem jensen {l : List ℝ} (hl : live l) (hne : l ≠ []) :
    l.sum^3/(l.length:ℝ)^2 ≤ cubes l ∧
    (l.sum^3/(l.length:ℝ)^2 = cubes l ↔ uniform l) := by
  have hp := List.sum_pos l hl hne
  have ht : 0 < (l.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  let q := l.sum/(l.length:ℝ)
  have he : l.sum^3/(l.length:ℝ)^2 = 3*q^2*l.sum-2*l.length*q^3 := by
    unfold q
    field_simp
    ring
  rw [he,sub_le_iff_le_add,sub_eq_iff_eq_add]
  exact supports hl (by unfold q; positivity)

theorem across (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    (x+y)^3/(a+b)^2 ≤ x^3/a^2+y^3/b^2 ∧
    ((x+y)^3/(a+b)^2 = x^3/a^2+y^3/b^2 ↔ b*x = a*y) := by
  let L := (b*(2*a+b)*x + a*(a+2*b)*y)/(a^2*b^2*(a+b)^2)
  have hp : 0 < L := by unfold L; positivity
  have he : x^3/a^2+y^3/b^2-(x+y)^3/(a+b)^2 = (b*x-a*y)^2 * L := by
    unfold L
    field_simp
    ring
  refine ⟨sub_nonneg.mp (he.ge.trans' (by positivity)),?_⟩
  rw [eq_comm,← sub_eq_zero,he,mul_eq_zero,or_iff_left hp.ne',sq_eq_zero_iff,sub_eq_zero]

end Groups

end Switching.Four
