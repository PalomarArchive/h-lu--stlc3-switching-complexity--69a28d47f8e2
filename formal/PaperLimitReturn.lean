module
public import MCSSStatementBase

public import PaperLimitFlow

@[expose] public section

/-! Limit return from (0,0,−1), with the same three duration coordinates
(A,D,C) as in the closing lemma. -/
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


def endpoint (κ c β : ℝ) (p : State) : State :=
  rise κ c β (down (rise κ c β (0,0,-1) p.1) p.2.1) p.2.2

def positive (p : State) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2

theorem word (κ c β : ℝ) (hp : positive p) :
    ∃ w : Trip (model κ c β) End (0,0,-1) (endpoint κ c β p),
      w.labels = [1,-1,1] ∧ w.time = p.1+p.2.1+p.2.2 := by
  let u := plus κ c β (0,0,-1) hp.1
  let v := minus κ c β (rise κ c β (0,0,-1) p.1) hp.2.1
  let z := plus κ c β (down (rise κ c β (0,0,-1) p.1) p.2.1) hp.2.2
  refine ⟨.cons (.inr rfl) u (.cons (.inl rfl) v (.cons (.inr rfl) z (.nil _))), rfl, ?_⟩
  simp [Trip.time,u,v,z,plus,minus,add_assoc]

theorem endpoint_xy (κ c β : ℝ) (p : State) :
    (endpoint κ c β p).1 = p.1-p.2.1+p.2.2 ∧
    (endpoint κ c β p).2.1 = κ/2*(p.1^2+(p.1-p.2.1+p.2.2)^2-(p.1-p.2.1)^2) := by
  simp [endpoint,rise,down]
  ring

def symmetric (a : ℝ) : State := (a,2*a,a)

theorem symmetric_positive (ha : 0 < a) : positive (symmetric a) :=
  ⟨ha, mul_pos zero_lt_two ha, ha⟩

theorem endpoint_symmetric (κ c β a : ℝ) :
    endpoint κ c β (symmetric a) = (0,0,-1+2/5*β*(c-κ/2)^2*a^5) := by
  ext <;> simp [endpoint,symmetric,rise,down,primitive] <;> ring

theorem on_curve (κ c β a t : ℝ) :
    let r := rise κ c β (0,0,-1) t
    let q := rise κ c β (down (rise κ c β (0,0,-1) a) (2*a)) t
    r.2.1 = κ/2*r.1^2 ∧ q.2.1 = κ/2*q.1^2 := by
  simp [rise,down]
  ring

theorem endpoint_analytic (κ c β : ℝ) (p : State) :
    AnalyticAt ℝ (endpoint κ c β) p := by
  unfold endpoint rise down primitive
  fun_prop

end Blowup

end Switching.Two.Paper
