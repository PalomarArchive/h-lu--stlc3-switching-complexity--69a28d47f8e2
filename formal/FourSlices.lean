module
public import MCSSStatementBase

public import FourLedger

@[expose] public section

/-! Off the two horizontal diagonals the ordered pair of modes fixes
both durations, so a two-piece budget has empty interior everywhere. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def project (j : Mode) (x y : ℝ) := (sgn j.1*x+sgn j.2*y)/2

theorem determined (hx : X [d,e] 0 = x) (hy : Y [d,e] 0 = y)
    (hp : y ≠ x) (hm : y ≠ -x) :
    d.2 = project d.1 x y ∧ e.2 = project e.1 x y := by
  subst x y
  rcases d with ⟨⟨i,j⟩,r⟩
  rcases e with ⟨⟨k,l⟩,s⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [X,Y,sx,sy,sgn,project,Bool.false_eq_true,ite_false,ite_true] at hp hm ⊢ <;>
    first | exact False.elim (hp (by linarith)) | exact False.elim (hm (by linarith)) |
      (constructor <;> linarith)

def projected (x y : ℝ) (ij : Mode × Mode) :=
  let v := [(ij.1,project ij.1 x y),(ij.2,project ij.2 x y)]
  cost v 0-gain v 0

theorem finite_fiber (hp : y ≠ x) (hm : y ≠ -x) (T : ℝ) :
    {z : ℝ | (x,y,z) ∈ reach T 1}.Finite := by
  apply (finite_range (projected x y)).subset
  rintro z ⟨w,hne,hw,hn,_,hc⟩
  obtain ⟨hx,hy,hz⟩ := endpoint ((chain_iff hw _ _).mp hc)
  match w with
  | [] => exact False.elim (hne rfl)
  | [d] =>
    have he : Y [d] 0 = X [d] 0 ∨ Y [d] 0 = -X [d] 0 := by
      cases h : d.1.1 <;> cases g : d.1.2 <;> simp [X,Y,sx,sy,h,g,sgn]
    rw [hx,hy] at he
    exact False.elim (he.elim hp hm)
  | [d,e] =>
    obtain ⟨hd,he⟩ := determined hx hy hp hm
    refine ⟨(d.1,e.1),?_⟩
    simp only [projected,← hd,← he]
    exact hz
  | _::_::_::_ => simp only [List.length_cons] at hn; omega

theorem empty_two (T : ℝ) : interior (reach T 1) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x,y,z⟩ h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨a,ha,he⟩ := (Ioo_infinite (show y-r < y+r by linarith)).exists_notMem_finite
    (show ({x,-x} : Set ℝ).Finite by simp)
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
  obtain ⟨b,hb',hf⟩ := (Ioo_infinite (show z-r < z+r by linarith)).exists_notMem_finite
    (finite_fiber he.1 he.2 T)
  apply hf
  apply hb
  rcases ha with ⟨ha₁,ha₂⟩
  rcases hb' with ⟨hb₁,hb₂⟩
  simp only [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff,abs_lt]
  exact ⟨hr,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem need_two (hi : (0:State) ∈ interior (reach T N)) : 2 ≤ N := by
  by_contra! h
  have hh := interior_mono (reach_mono (by omega : N ≤ 1)) hi
  rw [empty_two] at hh
  exact hh

end Groups

end Switching.Four
