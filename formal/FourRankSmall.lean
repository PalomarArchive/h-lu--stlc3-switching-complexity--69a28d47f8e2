module
public import MCSSStatementBase

public import FourRankSaw

@[expose] public section

/-! At N=2 both signed endpoint maps are submersions. Only the
nonnegative half of the last duration is used for the control. -/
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


def signed (i : Bool) (p : State) : State :=
  flow (i,!i)
    (flow (false,false) (flow (true,true) 0 (p.2.2/2+p.1)) (p.2.2/2)) p.2.1

theorem signed_xy (i : Bool) (p : State) :
    (signed i p).1 = 1*p.1+sgn i*p.2.1 ∧ (signed i p).2.1 = 1*p.1+(-sgn i)*p.2.1 := by
  cases i <;> simp [signed,flow,sgn]

theorem signed_gap (i : Bool) (p : State) :
    du (signed i p) = p.1 ∧ Three.gap i (signed i p) = p.2.1 := by
  rw [du,Three.gap,(signed_xy i p).1,(signed_xy i p).2]
  cases i <;> simp [sgn] <;> ring

theorem signed_zero (i : Bool) (s : ℝ) :
    signed i (base s) = (0,0,s^3-s^5) := by
  have hh : signed i (base s) = Three.point i s 0 := by
    simp [signed,base,Three.point,Three.base,run,du,Three.gap]
  rw [hh]
  exact Prod.ext (Three.horizontal i s 0).1 (Prod.ext (Three.horizontal i s 0).2
    ((Three.vertical i s).trans (one_mul _)))

theorem signed_rank (i : Bool) : signed i (base 1) = 0 ∧ Regular (signed i) 1 ∧
    (J (signed i) 1 (0,0,1)).2.2 = -2 := by
  have hf : ContDiff ℝ 1 (signed i) := by
    unfold signed flow xCost yGain
    fun_prop
  have hv : HasDerivAt (fun s => (signed i (base s)).2.2) (-2) 1 := by
    simpa [signed_zero] using height_speed (by norm_num : (0:ℝ) < 1)
  have hh := regular (b := fun _ => sgn i) hf (by fun_prop) (signed_xy i)
    (by cases i <;> norm_num [sgn]) hv (by norm_num)
  exact ⟨by rw [signed_zero]; norm_num,hh,vertical hh.strict.differentiableAt hv⟩

theorem one_side (i : Bool) (ht : 1 < T) :
    ∀ᶠ q in 𝓝 (0:State), 0 ≤ Three.gap i q → q ∈ reach T 2 := by
  obtain ⟨he,hr,_⟩ := signed_rank i
  have h₁ : ∀ᶠ p in 𝓝 (base 1), 0 < p.2.2 :=
    (isOpen_lt continuous_const continuous_snd.snd).mem_nhds (show (0:ℝ) < 1 by norm_num)
  have h₂ : ∀ᶠ p in 𝓝 (base 1), 0 < p.2.2/2+p.1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : State => p.2.2/2+p.1))).mem_nhds
      (by norm_num [base])
  have h₃ : ∀ᶠ p in 𝓝 (base 1), p.2.2+p.1+p.2.1 < T :=
    (isOpen_lt (by fun_prop : Continuous (fun p : State => p.2.2+p.1+p.2.1)) continuous_const).mem_nhds
      (by simpa [base] using ht)
  have h : ∀ᶠ q in 𝓝 (signed i (base 1)), 0 ≤ Three.gap i q → q ∈ reach T 2 := by
    apply hr.eventually
    filter_upwards [h₁,h₂,h₃] with p h₁ h₂ h₃ hg
    obtain ⟨hd,ha⟩ := signed_gap i p
    have hh := Three.realized (T := T) h₁ (by rwa [hd]) hg (by rwa [hd,ha])
    rw [Three.point,Three.base,hd,ha] at hh
    exact hh
  rwa [he] at h

theorem two_open (ht : 1 < T) : (0:State) ∈ interior (reach T 2) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [one_side true ht,one_side false ht] with p h₁ h₂
  rcases le_total p.2.1 p.1 with hh|hh
  · exact h₁ (by simp [Three.gap,sgn]; linarith)
  exact h₂ (by simp [Three.gap,sgn]; linarith)

theorem exact_iff (N : ℕ) (T : ℝ) :
    (0:State) ∈ interior (reach T N) ↔ 2 ≤ N ∧ 1/D N < T := by
  constructor
  · intro hi
    have hn := at_least_two hi
    obtain ⟨z,hz,hr⟩ := interior_axis hi
    exact ⟨hn,before_threshold hn hz hr⟩
  rintro ⟨hn,ht⟩
  by_cases h : N = 2
  · subst N
    apply two_open
    simpa [D,show Even 2 by decide,effective_two] using ht
  exact saw_open (by omega) ht

end Rank

end Switching.Four
