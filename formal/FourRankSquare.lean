module
public import MCSSStatementBase

public import FourRank
public import FourSquare

@[expose] public section

/-! The square comparison with the first duration and the first
horizontal speed as independent variations. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C s a₀ b₀ : ℝ} {F : State → State} {p : State}


def rectangle (a : ℝ) (p : State) :=
  Square.move (-a) false (Square.move (a+p.2.1) true 0 (p.2.2/2+p.1)) (p.2.2/2)

theorem rectangle_xy (a : ℝ) (p : State) :
    (rectangle a p).1 = a*p.1+(p.2.2/2+p.1)*p.2.1 ∧
      (rectangle a p).2.1 = 1*p.1+0*p.2.1 := by
  simp [rectangle,Square.move,sgn]
  ring

theorem rectangle_base (a s : ℝ) :
    rectangle a (base s) = (0,0,a^2*s^3-s^5) := by
  ext <;> simp [rectangle,base,Square.move,sgn,yGain]
  ring

theorem rectangle_speed (a : ℝ) :
    HasDerivAt (fun s => (rectangle a (base s)).2.2) (-2*a^4) a := by
  have h := hasDerivAt_id' a
  simp only [rectangle_base]
  apply (((h.fun_pow 3).const_mul (a^2)).fun_sub (h.fun_pow 5)).congr_deriv
  norm_num
  ring

theorem rectangle_rank (ha : 0 < a₀) :
    rectangle a₀ (base a₀) = 0 ∧ Regular (rectangle a₀) a₀ := by
  have hf : ContDiff ℝ 1 (rectangle a₀) := by
    unfold rectangle Square.move yGain
    fun_prop
  refine ⟨?_,regular (b := fun p => p.2.2/2+p.1) hf (by fun_prop) (rectangle_xy a₀)
    ?_ (rectangle_speed a₀) (by exact mul_ne_zero (by norm_num) (by positivity))⟩
  · rw [rectangle_base]
    ext <;> simp
    ring
  simp [base,ha.ne']

theorem square_open (hT : 0 < T) : (0:State) ∈ interior (Square.twoPieces T) := by
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min zero_lt_one hT)
  obtain ⟨ha₁,haT⟩ := lt_min_iff.mp hh
  obtain ⟨he,hr⟩ := rectangle_rank ha
  have h₀ : ∀ᶠ p in 𝓝 (base a), |a+p.2.1| < 1 :=
    (isOpen_lt (by fun_prop : Continuous (fun p : State => |a+p.2.1|)) continuous_const).mem_nhds
      (by simpa [base,abs_of_pos ha] using ha₁)
  have h₁ : ∀ᶠ p in 𝓝 (base a), 0 < p.2.2 :=
    (isOpen_lt continuous_const continuous_snd.snd).mem_nhds ha
  have h₂ : ∀ᶠ p in 𝓝 (base a), 0 < p.2.2/2+p.1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : State => p.2.2/2+p.1))).mem_nhds
      (by simp [base,ha])
  have h₃ : ∀ᶠ p in 𝓝 (base a), p.2.2+p.1 < T :=
    (isOpen_lt (by fun_prop : Continuous (fun p : State => p.2.2+p.1)) continuous_const).mem_nhds
      (by simpa [base] using haT)
  suffices rectangle a (base a) ∈ interior (Square.twoPieces T) by rwa [he] at this
  apply hr.interior
  filter_upwards [h₀,h₁,h₂,h₃] with p hv h₁ h₂ h₃
  exact ⟨_,_,by linarith only [h₃],_,Square.move_arc hv.le true 0 h₂,
    Square.move_arc (by simpa [abs_of_pos ha] using ha₁.le : |-a| ≤ 1) false _ (half_pos h₁)⟩

end Rank

end Switching.Four
