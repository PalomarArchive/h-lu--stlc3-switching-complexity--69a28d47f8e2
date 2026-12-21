module

public import AuxSeed.MatrixTaylor

@[expose] public section

/-! Exact column formulas of the signed-flow chart. The symbols G
and H₀ on the surface are physical-time rates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two.Affine.Flow
open Set Filter Metric Matrix NormedSpace
open scoped Topology Matrix.Norms.Operator Asymptotics

variable {M P : Mat} {r s x η w a b c : ℝ} {i j : Fin 4}

def f (η : ℝ) := -η^2/4-9*η^3/8+474617*η^4/2016
def fp (η : ℝ) := -η/2-27*η^2/8+474617*η^3/504
def Q (η w : ℝ) : Col := ![1,0,η,w+f η]
def read (M : Mat) (i : Fin 4) (η w : ℝ) := M i 0 + η*M i 2 + (w+f η)*M i 3
def space (M : Mat) (η w : ℝ) : State := (read M 1 η w,read M 2 η w,read M 3 η w)
def chart (q : State) := space (inverse q.1) q.2.1 q.2.2
def surface (r η : ℝ) := chart (r,η,0)

theorem f_deriv (η : ℝ) : HasDerivAt f (fp η) η := by
  have h := hasDerivAt_id' η
  unfold f fp
  convert (((h.pow 2).neg.div_const 4).sub (((h.pow 3).const_mul 9).div_const 8)).add
    (((h.pow 4).const_mul 474617).div_const 2016) using 1
  norm_num
  ring

theorem column (M : Mat) (η w : ℝ) (i : Fin 4) : (M *ᵥ Q η w) i = read M i η w := by
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Q,read]
  ring

def elem (i j : Fin 4) : Mat →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem entry {A : ℝ → Mat} (h : HasDerivAt A M r) (i j : Fin 4) :
    HasDerivAt (fun t => A t i j) (M i j) r :=
  (elem i j).hasFDerivAt.comp_hasDerivAt r h

theorem row (r : ℝ) (j : Fin 4) : inverse r 0 j = (1 : Mat) 0 j := by
  have h (t : ℝ) : HasDerivAt (fun t => inverse t 0 j) 0 t := by
    have hh := entry (inverse_deriv t) 0 j
    simp only [step,mul_zero,add_zero,Matrix.mul_apply,Matrix.neg_apply,Fin.sum_univ_four] at hh
    simpa [minus] using hh
  have hh := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) r 0
  simpa using hh

theorem leading (r : ℝ) (v : Col) : (inverse r *ᵥ v) 0 = v 0 := by
  simp [Matrix.mulVec,dotProduct,row,Matrix.one_apply]

theorem chart_column (r η w : ℝ) :
    inverse r *ᵥ Q η w = homogeneous 1 (chart (r,η,w)) := by
  funext i
  fin_cases i
  · exact leading r _
  all_goals exact column _ _ _ _

theorem pulled_top (r η w : ℝ) : (pulled r *ᵥ Q η w) 0 = 0 := by
  have h₀ : forward r = inverse (-r) := by rw [inverse_eq,neg_neg]
  rw [pulled,← mulVec_mulVec,← mulVec_mulVec,h₀,leading,chart_column,(matrices _).2]
  rfl

def base (η w : ℝ) := 1-87*(w+f η)
def D (r η w : ℝ) := read (pulled r) 1 η w / base η w
def dy (η w : ℝ) := (13*η+97*(w+f η))/2
def dz (η w : ℝ) := (-η+53*(w+f η))/2
def G (r η w : ℝ) := read (pulled r) 2 η w + dy η w * D r η w
def H (r η w : ℝ) := read (pulled r) 3 η w + dz η w * D r η w - fp η*G r η w
def H₀ (r η : ℝ) := H r η 0

def K (M : Mat) (η : ℝ) :=
  (read M 3 η 0-fp η * read M 2 η 0)*base η 0 +
    (dz η 0-fp η*dy η 0)*read M 1 η 0
def J (M : Mat) (η : ℝ) := read M 2 η 0*base η 0+dy η 0*read M 1 η 0

theorem numerator (r : ℝ) (h : base η 0 ≠ 0) :
    H₀ r η = K (pulled r) η / base η 0 ∧ G r η 0 = J (pulled r) η / base η 0 := by
  unfold H₀ H G K J D
  constructor <;> field_simp
  ring

end ProofSeedSwitching.Two.Affine.Flow
