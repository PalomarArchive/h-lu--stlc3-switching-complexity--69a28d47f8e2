module
public import MCSSStatementBase

public import PaperPCCost

@[expose] public section

/-! Summable error estimates. Each arc is charged once at its first
and last cell. When the arc has one cell it receives both charges. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}


def edges (n j : ℕ) : ℝ := (if j = 0 then 1 else 0)+(if j = n-1 then 1 else 0)

theorem edges_nonneg (n j : ℕ) : 0 ≤ edges n j := by
  unfold edges
  split_ifs <;> norm_num

theorem edge_weight (hj : j < n) (he : ¬ (0 < j ∧ j+1 < n)) : 1 ≤ edges n j := by
  unfold edges
  split_ifs <;> norm_num
  omega

theorem edge_total (hn : 0 < n) : ∑ j ∈ Finset.range n, edges n j = 2 := by
  have h₀ : n-1 < n := by omega
  simp [edges,Finset.sum_add_distrib,hn,h₀]
  norm_num

/-- Comparison to a raw midpoint sum. The number n of pieces counts
only rising legs for the endpoint alphabet and all legs for blends. -/
structure Score (i : Kind) (k : ℕ) (β K L ε : ℝ) (n : ℕ)
    (length moment cost boundary : ℝ) {F : Pair} {a b : State} (v : Trip F i.allows a b) : Prop where
  count : v.pieces i = n
  time : v.time = 2*v.clock-(b.1-a.1)
  clock : |v.clock-length| ≤ ε*length
  high : |v.amplitude k-moment| ≤ ε*L^(2*k)*length
  energy : |β*v.energy-K*cost| ≤ ε*L^(2*k)*(length+boundary*L)

variable {c₀ : State} {v : Trip F i.allows a₀ b₀} {v' : Trip F i.allows b₀ c₀}
  {h' m' C' r' : ℝ}

theorem Score.empty (F : Pair) (i : Kind) (k : ℕ) (β K L ε : ℝ) (a₀ : State) :
    Score i k β K L ε 0 0 0 0 0 (Trip.nil (F := F) a₀) := by
  have h₀ : (Trip.nil (F := F) (C := i.allows) a₀).pieces i = 0 := by cases i <;> rfl
  refine ⟨h₀,?_,?_,?_,?_⟩ <;>
    simp [Trip.time,Trip.clock,Trip.amplitude,Trip.energy,Trip.active,Trip.total]

theorem Score.append (p : Score i k β K L ε n h m C r v)
    (p' : Score i k β K L ε q h' m' C' r' v') :
    Score i k β K L ε (n+q) (h+h') (m+m') (C+C') (r+r') (v.append v') := by
  have h₀ : (v.append v').clock = v.clock+v'.clock := v.append_active v' _
  refine ⟨by rw [Trip.append_pieces,p.count,p'.count],?_,?_,?_,?_⟩
  · rw [Trip.append_time,h₀,p.time,p'.time]
    ring
  · rw [h₀,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add p.clock p'.clock)
  · rw [Trip.append_amplitude,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add p.high p'.high)
  rw [Trip.append_energy,mul_add β,mul_add K,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add p.energy p'.energy).trans_eq (by ring))

def LocalScore (i : Kind) (k : ℕ) (β K L ε : ℝ) (n j : ℕ) (h z : ℝ)
    {F : Pair} {a b : State} (v : Trip F i.allows a b) : Prop :=
  Score i k β K L ε 1 h (z^(2*k)*h) (z^2*h^i.j) (edges n j) v

def spanFactor (i : Kind) (ν P : ℝ) := (2/ν)^i.power*P^2

theorem spanFactor_pos (i : Kind) (hv : 0 < ν) (hp : 0 < P) :
    0 < spanFactor i ν P := by unfold spanFactor; positivity

theorem Run.cost (S : Run ν L h x y z) (hi : Two.Grid i k P L (y-x)) (hk : 4 ≤ k) :
    L^2*h^i.j ≤ spanFactor i ν P*L^(2*k)*h := by
  have hv := S.active.1
  have hh := S.length
  have h₁ : h ≤ 2/ν*(y-x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith only [S.rise]
  rw [Kind.j,pow_succ h i.power,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hh.le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h₁ _) (sq_nonneg _)).trans
  rw [mul_pow,spanFactor]
  linarith only [mul_le_mul_of_nonneg_left (hi.cost hk)
    (show 0 ≤ (2/ν)^i.power by positivity)]

end Switching.Two.Paper
