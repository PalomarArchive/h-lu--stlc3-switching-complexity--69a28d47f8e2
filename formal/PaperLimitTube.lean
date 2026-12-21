module
public import MCSSStatementBase

public import PaperLimitOpen
public import TwoBracket

@[expose] public section

/-! Uniform solvability on a neighborhood of the whole vertical segment,
including both endpoints. The scaled durations are bounded above and
bounded away from zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}

open Variation
variable {R : ℝ → Pair} {j : Bool}


def Inside (l r : ℝ) (p : State) : Prop :=
  p.1 ∈ Ioo l r ∧ p.2.1 ∈ Ioo l r ∧ p.2.2 ∈ Ioo l r

theorem inside_open {l : ℝ} (hl : 0 < l) (h₁ : l < a) (h₂ : a < r) :
    ∀ᶠ p in 𝓝 (symmetric a), Inside l (2*r) p := by
  have hh : IsOpen {p : State | Inside l (2*r) p} :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd.fst).inter (isOpen_Ioo.preimage continuous_snd.snd))
  exact hh.mem_nhds (show Inside l (2*r) (symmetric a) from by
    simp only [Inside,symmetric,mem_Ioo]; constructor <;> repeat' first | constructor | linarith)

def Tube (R : ℝ → Pair) (ε : ℝ) : Prop :=
  ∃ δ l r : ℝ, 0 < δ ∧ 0 < l ∧ 0 < r ∧ ∀ σ η X Y W : ℝ,
    |σ| ≤ δ → |η| ≤ δ → |X| ≤ δ → |Y| ≤ δ → W ∈ Icc (-1+ε/4) 2 →
      ∃ p, Inside l r p ∧ Three (R σ) η p (X,Y,W)

theorem tube (H : Scaled M κ c β R) (hk : 0 < κ) (hb : 0 < β)
    (hc : κ/2 < c) {ε : ℝ} (he : 0 < ε) : Tube R ε := by
  let K := 2/5*β*(c-κ/2)^2
  have hK : 0 < K := by
    have hh := sub_pos.mpr hc
    unfold K
    positivity
  obtain ⟨l,hl,hl'⟩ := Closing.root5 (show 0 < (ε/8)/K by positivity)
  obtain ⟨r,hr,hr'⟩ := Closing.root5 (show 0 < 4/K by positivity)
  let J := Icc (-1+ε/4) 2
  let P := fun (z : Params × Params) (w : ℝ) =>
    ∃ p, Inside l (2*r) p ∧ Three (R z.1.1) z.1.2 p (z.2.1,z.2.2,w)
  have hall : ∀ᶠ z in 𝓝 (0 : Params × Params), ∀ w ∈ J, P z w := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w hw
    have hp : 0 < w+1 := by linarith only [hw.1,he]
    obtain ⟨u,hu,hu'⟩ := Closing.root5 (div_pos hp hK)
    have hlu : l < u := by
      apply (pow_lt_pow_iff_left₀ hl.le hu.le (by decide : 5 ≠ 0)).mp
      rw [hl',hu']
      exact div_lt_div_of_pos_right (by linarith only [hw.1,he]) hK
    have hur : u < r := by
      apply (pow_lt_pow_iff_left₀ hu.le hr.le (by decide : 5 ≠ 0)).mp
      rw [hu',hr']
      exact div_lt_div_of_pos_right (by linarith only [hw.2]) hK
    have hq := local_tube H hk hb hc hu (inside_open hl hlu hur)
    have eq : endpoint κ c β (symmetric u) = (0,0,w) := by
      rw [endpoint_symmetric,hu']
      change ((0,0,-1+K*((w+1)/K)) : State) = (0,0,w)
      rw [mul_div_cancel₀ _ hK.ne']
      congr 2
      ring
    rw [eq] at hq
    let V := fun q : (Params × Params) × ℝ => (q.1.1,q.1.2.1,q.1.2.2,q.2)
    have ht : Tendsto V (𝓝 (0,w)) (𝓝 ((0:Params),((0,0,w):State))) :=
      ((show Continuous V by unfold V; fun_prop).continuousAt (x := (0,w))).tendsto
    exact ht.eventually hq
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨δ,l,2*r,hδ,hl,by positivity,?_⟩
  intro σ η X Y W hσ hη hX hY hW
  have hh : ‖((σ,η),(X,Y))‖ ≤ δ := by
    simp [Prod.norm_def,hσ,hη,hX,hY]
  exact h (mem_closedBall_zero_iff.mpr hh) W hW

end Blowup

end Switching.Two.Paper
